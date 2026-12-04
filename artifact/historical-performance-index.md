# Historical performance archive index

Raw archives are retained locally and are not committed. SHA-256 values below
allow an auditor to identify the exact immutable files.

## P0-2K

Path: `.experiments/scp-six-variant-full-exploratory`

- source baseline: `381a7233bdf0543752e3803dd115d88094c6bdde`
- cohort: 24 measured (`example` plus the final common 23); `vmach` excluded
- formal execution samples / blocks / compile samples: 5040 / 720 / 9360
- `formal_results=false`
- `manifest.json`: `67ad258fda088fe11b6557663c72504738c47cdd6621d655c21bf53cb71bc380`
- `raw_samples.csv`: `1c0cbc92de2e17f961bf72fd2bdb2e14d0bd7abbdc84b1975ecbb52d194c3050`
- `compile_times.csv`: `57a2e2ed1b8c74e24e5758e53543b7c4761bc54402cd45859ee535a9f5e03734`
- `aggregate_bootstrap.json`: `6f987ae77eb21ea1c54aabe5ba0fc0c4f954c3185c48e1571f9de38f6ea9a3bf`
- common-23 improvement: 36.7368%

## P0-2L.2

Path: `.experiments/scp-six-variant-replication-20261202`

- source baseline: `381a7233bdf0543752e3803dd115d88094c6bdde`
- cohort: 24 measured (`example` plus the final common 23); `vmach` excluded
- formal execution samples / blocks / compile samples: 5040 / 720 / 9360
- `formal_results=false`
- `manifest.json`: `45981895bac3ad077a62ad52ed59aff6b3e9e8f98ada509553836aa02963f4c5`
- `raw_samples.csv`: `7339c5ca7327cf7e4035a63df000f2188807f616c330679f24ed67d42c4e3f29`
- `compile_times.csv`: `31fbd4044fcafc3fa74f95c43eebe2357364939d9b62a7d6288a0d9883774d0a`
- `aggregate_bootstrap.json`: `76d71eb863dfce8e300a3eb853218c7a44c244f1461e6a4ec69d2be14010157d`
- common-23 improvement: 37.5923%

## P0-3H

Path: `/Users/yaodongdong/WorkPlace/project/Compcert-p03h-controlled/.experiments/scp-six-variant-controlled-final-r2`

- source baseline: historical performance implementation in an isolated worktree
- cohort: exactly the final common 23; `vmach` excluded
- formal execution samples / blocks / compile samples: 4830 / 690 / 8970
- `formal_results=false`
- `manifest.json`: `792ec027bfd8a737757163c720dd0c1199754ba5e4abd2c7abb6be6aa5c25a6a`
- `raw_samples.csv`: `c119e3be8bbaf5b06386b42ee2c425a3d2d3da7b187c2c09d64a9d005a1f148b`
- `compile_times.csv`: `6a75ae48e924daf05c4853c6c840991a3ae08715cf0150767866226145eb8c51`
- `aggregate_bootstrap.json`: `5046169364987f5444a18e6ac76423b228e2deef3dc41a768069ee726b6bbe49`
- common-23 improvement: 37.4786%

The complete checksum set, including summaries, calibration, failures, and
paper tables, is recorded in the P0-3K verification log. None of these files is
rewritten by the cohort audit.
