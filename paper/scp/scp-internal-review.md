# P0-3G internal SCP-style review

Review baseline: `381a7233bdf0543752e3803dd115d88094c6bdde`, tag
`scp-fused-ablation-v1`. This review treats the manuscript as an SCP journal
extension, not as a project progress report.

## A. Overall assessments

### Reviewer A — formal methods and semantics: **Weak Reject**

The manuscript is candid about its trusted boundary, but the formal content is
weaker than “Rocq-defined” may initially suggest. `Clight2Rustlight.v` contains
executable translation functions, not a source/target simulation. The fused
model is kernel checked, but both paths share `check_common`, the final access
definitions are isomorphic, and the main proofs reduce after one case split to
`reflexivity`. Moreover, `eligible_load_refines` and
`eligible_store_refines` do not use their eligibility hypotheses. The proof is
therefore a useful mechanized consistency check on a factored specification,
not verification of the Rust Runtime or printer.

The Runtime audit identifies the right remaining obligations: Borrowed
lifetime/provenance, Erased initialization and valid bit patterns, Heap's two
borrow mechanisms, `Rc` keepalive/Drop observations, closure capture before
offset checking, panic/unwind, and OCaml eligibility. These must remain
prominent. The paper is plausible as a systems/compiler paper with a small
mechanized model, but not yet as a strong formal-methods result.

### Reviewer B — compiler design and novelty: **Borderline**

The extension has a coherent architecture: Runtime-first compatibility,
allocation-level Static-first selection with atomic fallback, and checked
optimization inside the dynamic representation. Required Range and Access
Decision are concrete mechanisms rather than benchmark-name special cases.
The strongest systems insight is the combination of representation selection
and representation-preserving fusion.

The transformations are not equally novel. Temporary elimination and scoped
field mutation are familiar compiler ideas. Fused Access is interesting
because pointer derivation can fail, owner cloning can maintain liveness, and
store RHS/access failures have a nontrivial order. Static-first selects only
one native local allocation and two read-only slice parameters in the real
suite; it is a narrow prototype, not general ownership recovery. Scoped
struct-access should remain a supporting optimization rather than an
independent conceptual framework.

The extension over TASE is substantial in implementation, validation and
empirical analysis. It also corrects unsupported conference claims about an
integrated Split Tree and 100% success; those corrections are necessary, but
do not themselves constitute novelty.

### Reviewer C — experiments and systems evaluation: **Weak Reject / Borderline**

The infrastructure is strong: stage-specific failures, byte-exact stdout and
exit checks, isolated builds, raw samples, common batch sizes, randomized
seven-implementation blocks, 30 repetitions, complete regression reporting,
and paired block bootstrap. The geometric mean is correctly formed from
per-benchmark ratios of medians. Two runs agree in direction and magnitude.

The weakness is validity, not arithmetic. Both manifests have
`formal_results=false`; background load was uncontrolled and the first run
changed power source. The first run used the same recorded `ccomp` and config
checksums later frozen, but was not tied to a clean commit. The suite has only
25 mostly small programs and fixed inputs. External-process batching includes
startup and pipes. `clang -O3` and `rustc -O` are disclosed but non-equivalent
pipelines. Compilation medians pool heterogeneous programs and are descriptive
only. The 35--36% result is compelling exploratory evidence, not a final
controlled performance claim.

## B. Issues by severity

### Critical

1. **No end-to-end correctness theorem.**
   Evidence: `Clight2Rustlight.v` defines `transl_program` but no simulation;
   printer and Runtime are outside Rocq. The manuscript now discloses this.
   Resolving it requires connected source/target semantics, or at least a
   narrower theorem linking one translation fragment to the Runtime model.

2. **Fused abstract equality is weaker than its former presentation.**
   Evidence: shared `check_common`, computational proofs, unused eligibility
   premises. The manuscript has been corrected to call it a consistency and
   specification validation. A stronger result needs a nontrivial relational
   correspondence to distinct Runtime operations.

3. **Performance data are not controlled formal results.**
   Evidence: both manifests set `formal_results=false`. This remains unresolved.
   One clean-tag, stable-AC, controlled-background run is needed; prior runs
   must remain separate.

### Major

1. **Static-first soundness is engineering-only.** No theorem connects
   Required Range/Access Decision to generated indexing. This is disclosed but
   unresolved.
2. **Static-first real coverage is narrow.** Real hits are `sha3::bc` and two
   read-only parameters; StaticSplit has zero real hits. Candidate counts must
   not be presented as coverage.
3. **The safe Runtime API has unproved unsafe obligations.** Borrowed/Erased
   lifetimes, valid bit patterns, independently constructed borrow flags, and
   const writes remain trusted.
4. **Closure capture is outside the store trace.** Primitive target type does
   not alone prove all captures observationally silent.
5. **Benchmark representativeness is weak.** Twenty-five fixed-input programs
   do not establish broad C migration compatibility.
6. **Closest related work was incomplete.** Ownership Guided C-to-Rust
   Translation and Aliasing Limits are now added and compared.

### Minor

1. Required Range omitted that the observed index set must be nonempty: fixed.
2. The first run was described too close to a frozen-source run: fixed.
3. Alignment could be read as a per-access check: fixed to cast-time invariant.
4. Fused novelty needed distinction from ordinary temporary elimination: fixed.
5. The local arXiv PDF title disagreed with BibTeX: fixed to *Compiling C to
   Safe Rust, Formalized* (2024).

## C. Journal-extension assessment

The extension is **substantial but currently borderline for SCP**. It adds a
hybrid representation layer, two Runtime-preserving optimizations, strict
infrastructure, a six-way ablation, independent replication, and an explicit
correctness audit. These go well beyond adding benchmarks. Yet the formal
ambition is under-supported and the strongest performance claim is exploratory.

If only one technical item can be added, the most valuable is a nontrivial
correspondence/refinement relating distinct legacy and fused Runtime semantics
and making eligibility assumptions logically relevant. If only one empirical
item can be added, it is the controlled frozen-tag replication.

## D. Submission-critical TODOs

1. Run one controlled, clean-tag six-variant experiment, preserving it as a
   separate artifact and setting `formal_results=true` only if all gates hold.
2. Strengthen the fused proof with a non-definitional Runtime correspondence,
   or keep it explicitly positioned as a mechanized specification test.
3. Add independently sourced, longer-running programs or multiple inputs for
   key kernels; retain all failures.
4. Publish an artifact manifest containing source/tag, proofs, tests, raw data,
   analysis commands and checksums.
5. Perform final author-level claim/related-work review and migrate to the SCP
   template without weakening the correctness-boundary text.
