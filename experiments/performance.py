#!/usr/bin/env python3
"""Prepare, measure, and record Clight2Rust performance experiments."""

import argparse
import csv
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import random
import shutil
import signal
import subprocess
import tempfile
import time

try:
    from experiments import analyze_performance
except ImportError:  # Direct execution from experiments/.
    import analyze_performance


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CONFIG = Path(__file__).with_name("performance_config.json")
RUNTIME_FILES = ("ptr.rs", "callback.rs", "stdio.rs")
SAMPLE_FIELDS = [
    "benchmark", "implementation", "repetition", "block", "order_in_block",
    "warmup", "batch_size", "timing_scope", "total_duration_ns",
    "normalized_duration_ns", "returncode", "valid", "error_kind", "error",
    "stdout_sha256", "expected_stdout_sha256", "timestamp",
]
COMPILE_FIELDS = [
    "benchmark", "phase", "repetition", "duration_ns", "returncode", "valid",
    "error_kind", "error", "command_json", "timestamp",
]


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256_file(path):
    path = Path(path)
    return sha256_bytes(path.read_bytes())


def utc_now():
    return datetime.now(timezone.utc).isoformat()


def command_info(command, cwd=ROOT):
    result = run_process(command, cwd=cwd, timeout=15.0)
    return {
        "command": result["command"], "returncode": result["returncode"],
        "stdout": result["stdout"].decode("utf-8", "replace"),
        "stderr": result["stderr"].decode("utf-8", "replace"),
        "error_kind": result["error_kind"],
    }


def host_details():
    details = {"platform": platform.platform(), "machine": platform.machine(),
               "processor": platform.processor()}
    if platform.system() == "Darwin":
        os_info = command_info(["sw_vers"])
        hardware = command_info(["system_profiler", "SPHardwareDataType"])
        details["sw_vers"] = os_info
        allowed = ("Model Name", "Model Identifier", "Chip",
                   "Total Number of Cores", "Memory")
        parsed = {}
        for line in hardware["stdout"].splitlines():
            stripped = line.strip()
            for key in allowed:
                if stripped.startswith(key + ":"):
                    parsed[key] = stripped.split(":", 1)[1].strip()
        details["hardware"] = parsed
    return details


def run_process(command, *, cwd, timeout, stdin=b""):
    command = [str(item) for item in command]
    started = time.perf_counter_ns()
    record = {
        "command": command, "cwd": str(cwd), "returncode": None,
        "stdout": b"", "stderr": b"", "error_kind": None, "error": None,
    }
    try:
        with subprocess.Popen(
            command, cwd=cwd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, start_new_session=(os.name == "posix"),
        ) as process:
            try:
                record["stdout"], record["stderr"] = process.communicate(stdin, timeout=timeout)
            except subprocess.TimeoutExpired:
                if os.name == "posix":
                    os.killpg(process.pid, signal.SIGKILL)
                else:
                    process.kill()
                record["stdout"], record["stderr"] = process.communicate()
                record["error_kind"] = "timeout"
                record["error"] = f"exceeded {timeout} seconds"
            record["returncode"] = process.returncode
    except OSError as exc:
        record["error_kind"] = "launch"
        record["error"] = str(exc)
    record["duration_ns"] = time.perf_counter_ns() - started
    return record


def write_csv(path, fields, rows):
    path = Path(path)
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)


def append_csv(path, fields, rows):
    path = Path(path)
    exists = path.exists()
    with path.open("a", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, extrasaction="ignore")
        if not exists:
            writer.writeheader()
        writer.writerows(rows)


def load_config(path):
    config = json.loads(Path(path).read_text(encoding="utf-8"))
    if config.get("schema_version") != 1:
        raise ValueError("unsupported performance config schema")
    for key in ("warmups", "repetitions", "compile_repetitions", "max_batch_size"):
        if int(config[key]) < 0:
            raise ValueError(f"{key} must be nonnegative")
    for key in ("batch_target_ms", "batch_max_predicted_seconds",
                "run_timeout_seconds", "compile_timeout_seconds"):
        if float(config[key]) <= 0:
            raise ValueError(f"{key} must be positive")
    if int(config["max_batch_size"]) < 1:
        raise ValueError("max_batch_size must be positive")
    return config


def benchmark_policy(config, name):
    policy = dict(config.get("benchmarks", {}).get(name, {}))
    if name == "knucleotide" and "inputs" not in policy:
        policy["inputs"] = ["Results/knucleotide-input.txt"]
    return policy


def source_paths(test_dir, only=None):
    sources = sorted(Path(test_dir).resolve().glob("*.c"))
    if only:
        wanted = set(only)
        missing = wanted - {path.stem for path in sources}
        if missing:
            raise ValueError(f"unknown benchmarks: {sorted(missing)}")
        sources = [path for path in sources if path.stem in wanted]
    if not sources:
        raise ValueError("no benchmarks selected")
    return sources


def copy_inputs(source, policy, *destinations):
    for relative in policy.get("inputs", []):
        item = Path(relative)
        if item.is_absolute() or ".." in item.parts:
            raise ValueError(f"input must be a safe relative path: {relative}")
        for destination in destinations:
            target = Path(destination) / item
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source.parent / item, target)


def remove_outputs(policy, directory):
    for relative in policy.get("output_files", []):
        item = Path(relative)
        if item.is_absolute() or ".." in item.parts:
            raise ValueError(f"output must be a safe relative path: {relative}")
        path = Path(directory) / item
        if path.exists() and path.is_file():
            path.unlink()


def file_architecture(path):
    result = run_process(["file", str(Path(path).resolve())], cwd=ROOT, timeout=10.0)
    text = result["stdout"].decode("utf-8", "replace").strip()
    if "arm64" in text or "aarch64" in text:
        architecture = "arm64"
    elif "x86_64" in text:
        architecture = "x86_64"
    else:
        architecture = "unknown"
    return {"architecture": architecture, "file_output": text,
            "returncode": result["returncode"]}


def serialize_stage(result, log_prefix):
    log_prefix = Path(log_prefix)
    log_prefix.with_suffix(".stdout").write_bytes(result["stdout"])
    log_prefix.with_suffix(".stderr").write_bytes(result["stderr"])
    return {key: value for key, value in result.items() if key not in ("stdout", "stderr")}


def make_commands(source, case_dir, config, ccomp, runtime):
    name = source.stem
    rs = case_dir / f"{name}.rs"
    c_exe, rust_exe = case_dir / "program_c", case_dir / "program_rust"
    rust_target_flags = (["--target", config["rust_target"]]
                         if config.get("rust_target") else [])
    return {
        "c_compile": [config["c_compiler"], *config["c_flags"], str(source),
                      "-o", str(c_exe), *config.get("c_link_flags", [])],
        "translation": [str(Path(ccomp).resolve()), "-drustlight", str(source)],
        "rust_compile": [config["rust_compiler"], *config["rust_flags"], *rust_target_flags,
                         "-L", str(Path(runtime).resolve()), str(rs), "-o", str(rust_exe)],
        "c_run": [str(c_exe), *benchmark_policy(config, name).get("args", [])],
        "rust_run": [str(rust_exe), *benchmark_policy(config, name).get("args", [])],
    }


def preflight_one(source, experiment_dir, config, ccomp, runtime):
    name = source.stem
    policy = benchmark_policy(config, name)
    case_dir = experiment_dir / "prepared" / name
    case_dir.mkdir(parents=True, exist_ok=False)
    c_run_dir, rust_run_dir = case_dir / "c_run", case_dir / "rust_run"
    c_run_dir.mkdir()
    rust_run_dir.mkdir()
    for runtime_file in RUNTIME_FILES:
        shutil.copyfile(Path(runtime) / runtime_file, case_dir / runtime_file)
    copy_inputs(source, policy, c_run_dir, rust_run_dir)
    commands = make_commands(source, case_dir, config, ccomp, runtime)
    result = {
        "benchmark": name, "source": str(source), "source_sha256": sha256_file(source),
        "status": None, "reason": None, "commands": commands, "stages": {},
        "stdout_equal": None, "exit_code_equal": None, "output_files_equal": None,
        "prepared_dir": str(case_dir), "started_at": utc_now(),
    }
    stdin = policy.get("stdin", "").encode("utf-8")
    stage_order = ("c_compile", "c_run", "translation", "rust_compile", "rust_run")
    for stage_name in stage_order:
        cwd = c_run_dir if stage_name == "c_run" else rust_run_dir if stage_name == "rust_run" else case_dir
        remove_outputs(policy, cwd) if stage_name.endswith("_run") else None
        timeout = config["run_timeout_seconds"] if stage_name.endswith("_run") else config["compile_timeout_seconds"]
        stage = run_process(commands[stage_name], cwd=cwd, timeout=timeout,
                            stdin=stdin if stage_name.endswith("_run") else b"")
        result["stages"][stage_name] = serialize_stage(stage, case_dir / stage_name)
        if stage["error_kind"] or stage["returncode"] != 0:
            result["status"] = "PREFLIGHT_FAIL"
            result["reason"] = f"{stage_name}: {stage['error_kind'] or 'exit'} {stage['returncode']}"
            result["finished_at"] = utc_now()
            return result
        if stage_name == "c_run":
            c_stdout, c_code = stage["stdout"], stage["returncode"]
            c_files = {}
            for relative in policy.get("output_files", []):
                path = c_run_dir / relative
                c_files[relative] = path.read_bytes() if path.is_file() else None
        if stage_name == "translation" and not (case_dir / f"{name}.rs").is_file():
            result["status"] = "PREFLIGHT_FAIL"
            result["reason"] = "translation succeeded without Rust artifact"
            result["finished_at"] = utc_now()
            return result
        if stage_name == "rust_run":
            r_stdout, r_code = stage["stdout"], stage["returncode"]
    result["stdout_equal"] = c_stdout == r_stdout
    result["exit_code_equal"] = c_code == r_code
    rust_files = {}
    for relative in policy.get("output_files", []):
        path = rust_run_dir / relative
        rust_files[relative] = path.read_bytes() if path.is_file() else None
    result["output_files_equal"] = c_files == rust_files
    result["expected_stdout_sha256"] = sha256_bytes(c_stdout)
    result["expected_exit_code"] = c_code
    result["expected_output_files_sha256"] = {
        name: sha256_bytes(data) if data is not None else None for name, data in c_files.items()
    }
    result["binary_architectures"] = {
        "c": file_architecture(case_dir / "program_c"),
        "rust": file_architecture(case_dir / "program_rust"),
    }
    same_arch = (result["binary_architectures"]["c"]["architecture"] ==
                 result["binary_architectures"]["rust"]["architecture"] != "unknown")
    result["same_binary_architecture"] = same_arch
    failures = []
    if not result["stdout_equal"]:
        failures.append("stdout bytes differ")
    if not result["exit_code_equal"]:
        failures.append("exit codes differ")
    if c_code != 0:
        failures.append(f"both programs returned nonzero exit {c_code}")
    if not result["output_files_equal"]:
        failures.append("declared output files differ")
    if config.get("require_same_binary_architecture", True) and not same_arch:
        failures.append("C and Rust executable architectures differ or are unknown")
    result["status"] = "PASS" if not failures else "PREFLIGHT_FAIL"
    result["reason"] = "; ".join(failures) if failures else None
    result["finished_at"] = utc_now()
    return result


def git_output(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], check=True,
                          stdout=subprocess.PIPE, text=True).stdout.strip()


def create_manifest(experiment_dir, config, args, sources):
    ccomp = Path(args.ccomp).resolve()
    runtime = Path(args.runtime).resolve()
    ccomp_arch = file_architecture(ccomp)
    machine_arch = platform.machine()
    key_files = [ROOT / "benchmark.py", Path(__file__), Path(analyze_performance.__file__),
                 Path(args.config).resolve(), ccomp]
    key_files.extend(runtime / name for name in RUNTIME_FILES)
    git_status = git_output("status", "--porcelain")
    formal_requirements = {
        "not_smoke": not args.smoke,
        "clean_worktree": not bool(git_status),
        "all_25_benchmarks_selected": len(sources) == 25,
        "compile_stage_enabled": not args.skip_compile_times,
        "warmups_at_least_5": int(config["warmups"]) >= 5,
        "execution_repetitions_at_least_30": int(config["repetitions"]) >= 30,
        "compile_repetitions_at_least_30": int(config["compile_repetitions"]) >= 30,
        "batch_target_at_least_200ms": float(config["batch_target_ms"]) >= 200.0,
    }
    formal_results = all(formal_requirements.values())
    manifest = {
        "schema_version": 1,
        "purpose": "formal performance experiment" if formal_results else "framework validation / pilot",
        "formal_results": formal_results,
        "formal_requirements": formal_requirements,
        "created_at": utc_now(),
        "root": str(ROOT),
        "experiment_dir": str(experiment_dir),
        "git": {
            "commit": git_output("rev-parse", "HEAD"),
            "branch": git_output("branch", "--show-current"),
            "status_porcelain": git_status,
            "clean": not bool(git_status),
        },
        "platform": host_details(),
        "environment_controls": {
            "power_mode": "not controlled by the script; operator must record",
            "thermal_state": "not controlled by the script; operator must record",
            "cpu_affinity": "not set; macOS has no stable general affinity interface",
        },
        "tools": {
            "c_compiler": command_info([config["c_compiler"], "--version"]),
            "rust_compiler": command_info([config["rust_compiler"], "--version", "--verbose"]),
            "ccomp": command_info([str(ccomp), "-version"]),
        },
        "architectures": {
            "machine": machine_arch,
            "ccomp": ccomp_arch,
            "ccomp_via_rosetta": machine_arch in ("arm64", "aarch64") and
                                  ccomp_arch["architecture"] == "x86_64",
        },
        "configuration": config,
        "paths": {"ccomp": str(ccomp), "runtime": str(runtime),
                  "test_dir": str(Path(args.test_dir).resolve()),
                  "config": str(Path(args.config).resolve())},
        "measurement": {
            "clock": "time.perf_counter_ns",
            "warmups": config["warmups"], "repetitions": config["repetitions"],
            "compile_repetitions": config["compile_repetitions"],
            "random_seed": config["random_seed"],
            "batch_target_ms": config["batch_target_ms"],
            "batch_max_predicted_seconds": config["batch_max_predicted_seconds"],
            "max_batch_size": config["max_batch_size"],
            "timing_scope": "external process launches plus program execution and pipe collection",
            "bootstrap_resamples": config["bootstrap_resamples"],
        },
        "selected_benchmarks": [source.stem for source in sources],
        "key_files_sha256": {str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path): sha256_file(path)
                              for path in key_files},
    }
    (experiment_dir / "manifest.json").write_text(
        json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")
    return manifest


def prepare(experiment_dir, config, args, sources):
    known = config.get("known_exclusions", {})
    records, failures = [], []
    for source in sources:
        if source.stem in known and not args.include_known_failures:
            exclusion = known[source.stem]
            record = {"benchmark": source.stem, "source": str(source),
                      "source_sha256": sha256_file(source),
                      "status": exclusion["status"], "reason": exclusion["reason"]}
        else:
            record = preflight_one(source, experiment_dir, config, args.ccomp, args.runtime)
        records.append(record)
        if record["status"] != "PASS":
            failures.append(record)
        print(f"preflight {source.stem}: {record['status']}", flush=True)
    payload = {"schema_version": 1, "created_at": utc_now(), "benchmarks": records}
    (experiment_dir / "preflight.json").write_text(
        json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")
    (experiment_dir / "failures.json").write_text(
        json.dumps({"schema_version": 1, "failures": failures}, indent=2,
                   ensure_ascii=False), encoding="utf-8")
    return records


def load_preflight(experiment_dir):
    path = experiment_dir / "preflight.json"
    if not path.is_file():
        raise ValueError("preflight.json is missing; run --stage prepare first")
    return json.loads(path.read_text(encoding="utf-8"))["benchmarks"]


def measure_compile_times(experiment_dir, config, args):
    records = load_preflight(experiment_dir)
    rows = []
    output_path = experiment_dir / "compile_times.csv"
    write_csv(output_path, COMPILE_FIELDS, [])
    for record in records:
        if record["status"] != "PASS":
            continue
        source = Path(record["source"])
        prepared = Path(record["prepared_dir"])
        benchmark_rows = []
        for repetition in range(int(config["compile_repetitions"])):
            for phase in ("c_compile", "translation", "rust_compile"):
                with tempfile.TemporaryDirectory(prefix=f"{source.stem}-{phase}-",
                                                 dir=experiment_dir / "compile_work") as tmp:
                    work = Path(tmp)
                    for runtime_file in RUNTIME_FILES:
                        shutil.copyfile(Path(args.runtime) / runtime_file, work / runtime_file)
                    if phase == "c_compile":
                        command = [config["c_compiler"], *config["c_flags"], str(source),
                                   "-o", str(work / "program_c"),
                                   *config.get("c_link_flags", [])]
                    elif phase == "translation":
                        command = [str(Path(args.ccomp).resolve()), "-drustlight", str(source)]
                    else:
                        shutil.copyfile(prepared / f"{source.stem}.rs", work / f"{source.stem}.rs")
                        rust_target_flags = (["--target", config["rust_target"]]
                                             if config.get("rust_target") else [])
                        command = [config["rust_compiler"], *config["rust_flags"],
                                   *rust_target_flags,
                                   "-L", str(Path(args.runtime).resolve()),
                                   str(work / f"{source.stem}.rs"), "-o", str(work / "program_rust")]
                    result = run_process(command, cwd=work,
                                         timeout=config["compile_timeout_seconds"])
                    valid = result["error_kind"] is None and result["returncode"] == 0
                    expected_artifact = {
                        "c_compile": work / "program_c",
                        "translation": work / f"{source.stem}.rs",
                        "rust_compile": work / "program_rust",
                    }[phase]
                    valid = valid and expected_artifact.is_file()
                    error = result["error"] or ""
                    if not valid and result["stderr"]:
                        error = result["stderr"][:4096].decode("utf-8", "replace")
                    benchmark_rows.append({
                        "benchmark": source.stem, "phase": phase,
                        "repetition": repetition, "duration_ns": result["duration_ns"],
                        "returncode": result["returncode"], "valid": str(valid).lower(),
                        "error_kind": result["error_kind"] or "",
                        "error": error,
                        "command_json": json.dumps(result["command"]), "timestamp": utc_now(),
                    })
        append_csv(output_path, COMPILE_FIELDS, benchmark_rows)
        rows.extend(benchmark_rows)
        print(f"compile timing {source.stem}: {config['compile_repetitions']} repetitions", flush=True)
    return rows


def execution_order(warmups, repetitions, seed):
    rng = random.Random(seed)
    order = []
    for warmup, count in ((True, warmups), (False, repetitions)):
        for block in range(count):
            implementations = ["c", "rust"]
            rng.shuffle(implementations)
            for position, implementation in enumerate(implementations):
                order.append((warmup, block, position, implementation))
    return order


def calibrate_batch_size(c_duration_ns, rust_duration_ns, target_ns, max_batch_size,
                         max_predicted_batch_ns=None):
    values = (c_duration_ns, rust_duration_ns)
    if any(not isinstance(value, int) or value <= 0 for value in values):
        raise ValueError("calibration timings must be positive integer nanoseconds")
    if target_ns <= 0 or max_batch_size < 1:
        raise ValueError("invalid calibration target or batch limit")
    faster = min(values)
    batch_size = min(max_batch_size, max(1, math.ceil(target_ns / faster)))
    if max_predicted_batch_ns is not None:
        if max_predicted_batch_ns <= 0:
            raise ValueError("predicted batch duration limit must be positive")
        slowest = max(values)
        duration_cap = max(1, math.floor(max_predicted_batch_ns / slowest))
        batch_size = min(batch_size, duration_cap)
    return batch_size


def normalize_batch_duration(total_duration_ns, batch_size):
    if not isinstance(total_duration_ns, int) or total_duration_ns <= 0:
        raise ValueError("total duration must be positive integer nanoseconds")
    if not isinstance(batch_size, int) or batch_size <= 0:
        raise ValueError("batch size must be a positive integer")
    return total_duration_ns / batch_size


def run_batch(command, *, cwd, stdin, timeout, batch_size, expected_stdout,
              expected_exit, policy, expected_files):
    started = time.perf_counter_ns()
    last = None
    valid = True
    error = None
    for _ in range(batch_size):
        remove_outputs(policy, cwd)
        last = run_process(command, cwd=cwd, timeout=timeout, stdin=stdin)
        if last["error_kind"] or last["returncode"] != expected_exit or last["stdout"] != expected_stdout:
            valid = False
            error = last["error"] or "exit code or stdout differed from preflight"
            break
        for relative, expected_hash in expected_files.items():
            path = Path(cwd) / relative
            actual = sha256_file(path) if path.is_file() else None
            if actual != expected_hash:
                valid = False
                error = f"declared output mismatch: {relative}"
                break
        if not valid:
            break
    total = time.perf_counter_ns() - started
    completed = batch_size if valid else 0
    return {
        "total_duration_ns": total,
        "normalized_duration_ns": normalize_batch_duration(total, batch_size) if valid else "",
        "returncode": last["returncode"] if last else None,
        "valid": valid and completed == batch_size,
        "error_kind": (last["error_kind"] if last else "no_run") or "",
        "error": error or "",
        "stdout_sha256": sha256_bytes(last["stdout"]) if last else "",
    }


def measure_execution(experiment_dir, config):
    records = load_preflight(experiment_dir)
    rows, calibration = [], {}
    output_path = experiment_dir / "raw_samples.csv"
    calibration_path = experiment_dir / "calibration.json"
    write_csv(output_path, SAMPLE_FIELDS, [])
    for record in records:
        if record["status"] != "PASS":
            continue
        name = record["benchmark"]
        prepared = Path(record["prepared_dir"])
        policy = benchmark_policy(config, name)
        stdin = policy.get("stdin", "").encode("utf-8")
        expected_stdout = (prepared / "c_run.stdout").read_bytes()
        expected_exit = int(record["expected_exit_code"])
        expected_files = record.get("expected_output_files_sha256", {})
        commands = {"c": record["commands"]["c_run"], "rust": record["commands"]["rust_run"]}
        run_dirs = {"c": prepared / "c_run", "rust": prepared / "rust_run"}
        calibration_ns = {}
        for implementation in ("c", "rust"):
            probe = run_batch(commands[implementation], cwd=run_dirs[implementation], stdin=stdin,
                              timeout=config["run_timeout_seconds"], batch_size=1,
                              expected_stdout=expected_stdout, expected_exit=expected_exit,
                              policy=policy, expected_files=expected_files)
            if not probe["valid"]:
                calibration[name] = {"status": "CALIBRATION_FAIL",
                                     "implementation": implementation,
                                     "reason": probe["error"]}
                calibration_path.write_text(
                    json.dumps({"schema_version": 1, "benchmarks": calibration}, indent=2),
                    encoding="utf-8")
                break
            calibration_ns[implementation] = int(probe["total_duration_ns"])
        if len(calibration_ns) != 2:
            continue
        batch_size = calibrate_batch_size(
            calibration_ns["c"], calibration_ns["rust"],
            int(float(config["batch_target_ms"]) * 1_000_000),
            int(config["max_batch_size"]),
            int(float(config["batch_max_predicted_seconds"]) * 1_000_000_000),
        )
        calibration[name] = {"single_run_ns": calibration_ns, "batch_size": batch_size,
                             "target_ms": config["batch_target_ms"],
                             "max_predicted_seconds": config["batch_max_predicted_seconds"],
                             "faster_side_predicted_batch_ms":
                                 min(calibration_ns.values()) * batch_size / 1_000_000.0,
                             "slower_side_predicted_batch_ms":
                                 max(calibration_ns.values()) * batch_size / 1_000_000.0,
                             "target_reached_for_faster_side":
                                 min(calibration_ns.values()) * batch_size >=
                                 float(config["batch_target_ms"]) * 1_000_000,
                             "mode": "external repeated process launches"}
        benchmark_rows = []
        for warmup, block, position, implementation in execution_order(
                int(config["warmups"]), int(config["repetitions"]),
                int(config["random_seed"]) + sum(name.encode("utf-8"))):
            measured = run_batch(
                commands[implementation], cwd=run_dirs[implementation], stdin=stdin,
                timeout=config["run_timeout_seconds"], batch_size=batch_size,
                expected_stdout=expected_stdout, expected_exit=expected_exit,
                policy=policy, expected_files=expected_files,
            )
            benchmark_rows.append({
                "benchmark": name, "implementation": implementation,
                "repetition": block, "block": block, "order_in_block": position,
                "warmup": str(warmup).lower(), "batch_size": batch_size,
                "timing_scope": "external_process_batch",
                "total_duration_ns": measured["total_duration_ns"],
                "normalized_duration_ns": measured["normalized_duration_ns"],
                "returncode": measured["returncode"],
                "valid": str(measured["valid"]).lower(),
                "error_kind": measured["error_kind"], "error": measured["error"],
                "stdout_sha256": measured["stdout_sha256"],
                "expected_stdout_sha256": record["expected_stdout_sha256"],
                "timestamp": utc_now(),
            })
        append_csv(output_path, SAMPLE_FIELDS, benchmark_rows)
        rows.extend(benchmark_rows)
        calibration_path.write_text(
            json.dumps({"schema_version": 1, "benchmarks": calibration}, indent=2),
            encoding="utf-8")
        print(f"execution timing {name}: batch={batch_size}, "
              f"warmups={config['warmups']}, repetitions={config['repetitions']}", flush=True)
    calibration_path.write_text(
        json.dumps({"schema_version": 1, "benchmarks": calibration}, indent=2),
        encoding="utf-8")
    return rows


def apply_overrides(config, args):
    config = json.loads(json.dumps(config))
    for argument, key in ((args.warmups, "warmups"), (args.repetitions, "repetitions"),
                          (args.compile_repetitions, "compile_repetitions"),
                          (args.batch_target_ms, "batch_target_ms"),
                          (args.seed, "random_seed")):
        if argument is not None:
            config[key] = argument
    return config


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=("all", "prepare", "compile", "execute", "analyze"),
                        default="all", help="Run one independently restartable stage")
    parser.add_argument("--experiment-dir", type=Path,
                        help="Existing directory for later stages; new directory for prepare/all")
    parser.add_argument("--config", type=Path, default=DEFAULT_CONFIG)
    parser.add_argument("--test-dir", type=Path, default=ROOT / "test/c")
    parser.add_argument("--runtime", type=Path, default=ROOT / "runtime")
    parser.add_argument("--ccomp", type=Path, default=ROOT / "ccomp")
    parser.add_argument("--only", action="append", help="Benchmark stem; repeatable")
    parser.add_argument("--include-known-failures", action="store_true")
    parser.add_argument("--warmups", type=int)
    parser.add_argument("--repetitions", type=int)
    parser.add_argument("--compile-repetitions", type=int)
    parser.add_argument("--batch-target-ms", type=float)
    parser.add_argument("--seed", type=int)
    parser.add_argument("--skip-compile-times", action="store_true")
    parser.add_argument("--smoke", action="store_true",
                        help="Mark manifest and outputs as framework validation, not formal data")
    args = parser.parse_args(argv)
    if args.experiment_dir:
        experiment_dir = args.experiment_dir.resolve()
    else:
        stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
        experiment_dir = ROOT / ".experiments" / f"scp-performance-{stamp}-{os.getpid()}"
    requested_config = apply_overrides(load_config(args.config), args)
    if args.stage not in ("all", "prepare"):
        if not experiment_dir.is_dir():
            parser.error("experiment directory does not exist")
        manifest_path = experiment_dir / "manifest.json"
        if not manifest_path.is_file():
            parser.error("manifest.json is missing")
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        config = manifest["configuration"]
        explicit_overrides = {
            "warmups": args.warmups, "repetitions": args.repetitions,
            "compile_repetitions": args.compile_repetitions,
            "batch_target_ms": args.batch_target_ms, "random_seed": args.seed,
        }
        mismatches = {key: value for key, value in explicit_overrides.items()
                      if value is not None and value != config[key]}
        if mismatches:
            parser.error(f"later stages must use manifest configuration; mismatches: {mismatches}")
        args.ccomp = Path(manifest["paths"]["ccomp"])
        args.runtime = Path(manifest["paths"]["runtime"])
        args.test_dir = Path(manifest["paths"]["test_dir"])
    else:
        config = requested_config
    if config["warmups"] < 0 or config["repetitions"] < 1 or config["compile_repetitions"] < 0:
        parser.error("warmups must be nonnegative; repetitions positive")
    sources = source_paths(args.test_dir, args.only)
    if args.stage in ("all", "prepare"):
        experiment_dir.mkdir(parents=True, exist_ok=False)
        (experiment_dir / "prepared").mkdir()
        (experiment_dir / "compile_work").mkdir()
        (experiment_dir / "logs").mkdir()
        create_manifest(experiment_dir, config, args, sources)
        prepare(experiment_dir, config, args, sources)
    if args.stage in ("all", "compile") and not args.skip_compile_times:
        measure_compile_times(experiment_dir, config, args)
    if args.stage in ("all", "execute"):
        measure_execution(experiment_dir, config)
    if args.stage in ("all", "analyze"):
        payload = analyze_performance.analyze_directory(experiment_dir)
        print("geometric mean slowdown:", payload["geometric_mean_slowdown"])
    print("experiment directory:", experiment_dir)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
