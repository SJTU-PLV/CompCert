# Static-first coverage audit

## Method and denominators

`experiments/analyze_static_coverage.py` runs the existing compiler with
`-drustlight -fstatic-direct` in an isolated directory for each member of the
23-program common performance cohort.  It parses only the compiler's existing
`[static-direct]` diagnostics; it neither changes authorization nor infers
decisions from generated Rust.  The machine-readable outputs are
`static-coverage-results.json` and `static-coverage-results.csv`.

The following denominators must not be mixed:

- **allocation candidates** are fixed local arrays collected by the analysis;
- **accepted allocations** are caller allocations assigned a native
  representation, either a native local array or an allocation supplying a
  native read-only slice;
- **array/allocation access occurrences** are uses attributed to accepted
  caller allocations by the existing diagnostic;
- **slice-access decisions** are normalized callee dereferences;
- **slice-call decisions** are authorized call sites.

The current implementation stores one `candidate.reason`, not a set of all
reasons.  Consequently the rejection table is a mutually exclusive **primary
reason** count.  It cannot support a claim about the frequency of secondary
escape, alias, cast, offset, and call-effect causes.  The separate
`required-range unknown` counter concerns parameter-range analysis and is not
an additional allocation rejection count.

## Common-cohort result

Across the 23 programs, the analysis collected 23 allocation candidates.  It
accepted 5 (21.7%) and kept 18 (78.3%) on the Runtime path.  The accepted set
consists of one direct native array (`sha3::keccakf::bc`) and four caller
allocations that supply two read-only slice parameters: `almabench::planetpv`
`epoch` (two `jd` allocations) and `siphash24::crypto_auth` `k` (two `k`
allocations).  The diagnostics report 91 selected caller-allocation access
occurrences, 18 callee slice-access decisions, and 4 native slice-call
decisions.  These are static counts, not dynamic execution frequencies.

Primary reasons for the 18 rejected allocations are:

| Primary reason | Rejected allocations | Denominator |
|---|---:|---|
| `CallReceivesAllocation` | 16 | 18 dynamic candidates |
| `UnsupportedElementType` | 2 | 18 dynamic candidates |

The read-only parameter pass additionally reported 11 unknown required ranges.
They are diagnostics over parameter candidates and do not add 11 allocations
to the rejection denominator.

## Per-program result

| benchmark | candidates | accepted | dynamic | selected allocation accesses | slice accesses | slice calls | primary rejection |
|---|---:|---:|---:|---:|---:|---:|---|
| aes | 4 | 0 | 4 | 0 | 0 | 0 | CallReceivesAllocation=4 |
| almabench | 6 | 2 | 4 | 6 | 2 | 2 | CallReceivesAllocation=2; UnsupportedElementType=2 |
| binarytrees | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| bisect | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| chomp | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| fannkuch | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| fft | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| fftsp | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| fftw | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| fib | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| integr | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| knucleotide | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| lists | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| mandelbrot | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| nbody | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| nsieve | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| nsievebits | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| perlin | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| qsort | 0 | 0 | 0 | 0 | 0 | 0 | -- |
| sha1 | 4 | 0 | 4 | 0 | 0 | 0 | CallReceivesAllocation=4 |
| sha3 | 4 | 1 | 3 | 83 | 0 | 0 | CallReceivesAllocation=3 |
| siphash24 | 5 | 2 | 3 | 2 | 16 | 2 | CallReceivesAllocation=3 |
| spectral | 0 | 0 | 0 | 0 | 0 | 0 | -- |

## Representative validation beyond the performance hits

No synthetic input was added merely to increase the numerator.  The existing
`tests/static_direct/` suite already contains independent, legal C programs
covering more structures than the three real benchmark hits.  The complete
script passed in this audit.  Positive direct-array cases include `i32_rw`,
`u64_loop`, `f64_rw`, `multiple_arrays`, and loop-varying or repeated accesses.
Positive read-only cases include two slice parameters, repeated calls, nested
constant offsets, an interior pointer, a backward constant offset, exact and
sparse required ranges, and same-ident/different-function decision keys.

The same suite verifies whole-allocation fallback for address escape, unknown
external and function-pointer calls, aliases, global storage, pointer return,
may-write calls, cross-type casts, pointer--integer round trips, one-past
values, inconsistent callers, unknown loop ranges, insufficient available
ranges, and checked-arithmetic overflow.  Each defined-C case compares C and
Rust stdout and exit status; the script also inspects whether native syntax or
the Runtime fallback was actually generated.  These are synthetic regression
cases, not independent-project evidence and not members of the performance
cohort.

## Limits

The result demonstrates conservative selection and fallback, not broad native
coverage: only 3 of 23 real programs contain an accepted allocation, and 18 of
23 collected allocations stay dynamic.  The diagnostic API does not retain
all rejection reasons, so a future multi-reason study would require an
analysis-interface change.  Static counts do not establish hotness, and no
soundness theorem connects the OCaml selection pass to all source programs.

