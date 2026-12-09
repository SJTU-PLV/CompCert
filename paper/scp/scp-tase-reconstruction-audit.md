# TASE-to-SCP reconstruction audit

This audit is based directly on
`paper/clight2rustlight/main_final.tex` (1,045 lines), not on a later summary.
The conference source remains unchanged. Line numbers below refer to that file.

## 1. Conference-paper identity and narrative

- **Title (lines 141--142):** *Clight2Rust: Translating a Subset of C into
  Safe Rust with a Small Trusted Runtime*.
- **Abstract (lines 171--179):** motivates memory-safe migration, introduces a
  lightweight Clight-to-Rust translation, centers `Ptr<T>` and a small trusted
  Runtime, and validates outputs against C compilers. It does not report the
  later strict 23/24 denominator.
- **Core research question:** how to translate the CompCert Clight subset into
  compiling Rust while representing C aliasing, pointer arithmetic, and
  lifetimes through an explicitly checked Runtime rather than exposing raw
  pointers throughout generated code.
- **Narrative order:** motivation and semantic gap; CompCert/Clight and
  Rustlight; pointer abstraction and critical cases; end-to-end framework and
  four translation levels; evaluation; limitations; conclusion; implementation
  appendix.

The previous SCP draft retained the pointer Runtime and translation at a high
level but made Static-first and fused access the visual and rhetorical center.
The TASE-based revision restores the full translator, intermediate language,
four translation levels, pointer cases, printer, and Runtime as the main body.

## 2. Section inventory and preservation plan

| TASE source location | Content | Previous SCP | TASE-based revision | Required correction |
|---|---|---|---|---|
| 182--227 | Introduction: memory safety, C/Rust semantic gap, prior approaches, contributions | Compressed and optimization-led | Sec. 1, restored as system motivation and contribution sequence | Remove claims of 100% success, complete safety, and implemented Split Tree |
| 228--321 | CompCert/Clight, Rustlight, syntax comparison, related work | Background compressed; syntax listings absent | Sec. 2 plus Related Work | Preserve syntax; separate formal definition from proved theorem |
| 322--475 | Clight block/offset model and `Ptr<T>` abstraction | Runtime discussion retained but detached from original mapping | Secs. 3 and 5 | Update owner variants, allocation/range semantics, cast and unsafe boundary from current `ptr.rs` |
| 476--532 | Dynamic-offset example and comparison with a purely static approach | Not preserved as the original three-listing sequence | Sec. 3 overview example | Avoid attributing exact generated code to Scylla; label rejected/static-only path as schematic |
| 533--683 | Mutable aliasing, pointer arithmetic/ownership, lifetime-extension cases | Mostly summarized | Sec. 5 | Preserve all nine listings; correct overly broad safety wording |
| 684--705 | Array decay/casting and initialization | Mentioned only briefly | Secs. 4--5 | Replace obsolete `ArrayPtrCastExt` details with current `Ptr::cast`/borrowed or erased-owner boundary where needed |
| 706--846 | Pipeline figure, four translation phases, expression algorithm, printer and Runtime | Reduced to one baseline section | Secs. 3--5, central technical body | Preserve expression/statement/function/program hierarchy; mark Algorithm 1 as explanatory pseudocode, not the exact Rocq function |
| 847--933 | Evaluation questions, 24-row table, old 1.70x discussion | Replaced by strict evaluation | Sec. 8 | Preserve RQ structure and program categories, replace every old number with the auditable 24-source/23-PASS and common-23 data |
| 934--956 | Limitations, conclusion, funding | Rewritten | Secs. 10--11 and declarations | No inherited funding; retain explicit lack of end-to-end theorem |
| 967--1024 | Implementation appendix: Rocq translation, printer, initialization, wrappers, Runtime | Distributed across SCP sections | Secs. 4--5 and appendix notes | Retain component mapping but remove unsupported “verified translation logic” wording |
| 1025--1043 | Detailed limitations | Partly retained | Sec. 10 | Update provenance, owner, library, concurrency, and formal trust boundary |

## 3. Formal figures

The active TASE source has **two figures**.

| Figure | Source lines | Caption / label | Previous SCP | Revision decision |
|---|---:|---|---|---|
| 1 | 339--384 | “Mapping from C pointers to the unified `Ptr<T>` abstraction”, `fig:memory_mapping` | Replaced by an owner table and a newer architecture figure | Retain as an updated TikZ provenance/offset/allocation-range mapping in Sec. 5 |
| 2 | 711--763 | “End-to-end translation pipeline of Clight2Rust”, `fig:workflow` | Replaced by a more optimization-oriented architecture diagram | Retain the original C→Clight→Rustlight→Rust→executable pipeline and add extension annotations without removing the original arrows |

Both figures are repository-owned TikZ, not external bitmap copies. The new
captions cite the conference paper and mark the architecture as adapted. The
publisher-permission question remains an author-controlled submission item.

## 4. Active code listings

There are **14 active `lstlisting` environments**. Commented-out examples are
not counted.

| No. | Lines | Language / content | Previous SCP | Revision decision |
|---:|---:|---|---|---|
| 1 | 247--264 | Clight expression syntax (`lst:clight`) | Absent | Retain in Sec. 2 |
| 2 | 269--286 | Rustlight expression/place syntax (`lst:rustlight`) | Abbreviated schematic only | Retain in Sec. 2 and state that it is an excerpt |
| 3 | 480--491 | C dynamic-offset function (`lst:c_example`) | Absent | Retain in Sec. 3 |
| 4 | 497--509 | Schematic static-only failure (`lst:scylla_failure`) | Absent | Retain but relabel as schematic, not literal Scylla output |
| 5 | 515--529 | Runtime-backed Rust (`lst:rust_example`) | Different running example | Retain with current method spelling and bounded claim |
| 6 | 541--546 | C mutable aliasing | Absent | Retain in Sec. 5 |
| 7 | 550--557 | Incorrect deep-copy Rust | Absent | Retain in Sec. 5 |
| 8 | 560--565 | `Ptr` aliasing Rust | Absent | Retain in Sec. 5 |
| 9 | 571--576 | C pointer arithmetic/ownership | Absent | Retain in Sec. 5 |
| 10 | 582--587 | `Ptr` offset Rust | Absent | Retain in Sec. 5 |
| 11 | 593--599 | C lifetime extension | Absent | Retain in Sec. 5 |
| 12 | 605--611 | Rejected borrowed temporary Rust | Absent | Retain in Sec. 5 |
| 13 | 615--621 | `Ptr` lifetime extension | Absent | Retain in Sec. 5 |
| 14 | 689--695 | Array-to-pointer/cast trait sketch | Absent | Preserve the technical role, but revise the code to match current constructors/cast boundary rather than reproduce obsolete API text |

The revision also retains the journal-only listings for scoped structure access,
fused checked access, and capture-aware ordering after the baseline system has
been fully explained.

## 5. Algorithm and pseudocode

The TASE source has **one active algorithm**:

- lines 786--836, Algorithm `alg:translation`, “Core Recursive Translation
  Logic in `transl_expr`”. It shows constants, temporaries, pointer addition,
  dereference, and field access.

It is retained in the Clight-to-Rustlight translation section. The revised text
labels it as explanatory pseudocode and cross-references the actual Rocq
functions, because the conference algorithm uses schematic `Rcall`/`Rmethod`
constructors rather than being a verbatim extract from the current AST.

The commented-out `Ptr<T>` algorithm at lines 433--453 is not counted as an
active algorithm. Its three-field idea is preserved through the pointer figure,
owner table, and Runtime description.

## 6. Mathematical definitions and formal syntax

The source contains no active `equation`, `align`, or display-math environment;
its formal content is embedded in prose, inline mathematics, syntax listings,
and pseudocode. The revision preserves:

1. the Clight pointer model `(b, δ)`;
2. the ownership/iterator distinction;
3. the Clight `expr` excerpt;
4. the Rustlight `pexpr`/`place` excerpt;
5. the type mapping `τ_C → τ_R`;
6. the four-level translation structure:
   `transl_expr`, `transl_statement`, `transl_function`, `trans_program`;
7. the `load`, `store`, `offset`, allocation, null, and cast boundary;
8. the intended simulation as an unproved end-to-end goal, clearly separated
   from the journal-only local fused-access refinement.

The previous SCP draft preserved items 1, 5, 6, and 7 mostly in prose, but did
not preserve both syntax excerpts, the full four-level narrative, or the
conference expression algorithm at comparable prominence.

## 7. Experimental table and questions

The TASE source has **one active table**, lines 877--914, containing 24
benchmarks and an old mean-overhead claim of 1.70x. The table's evaluation
questions—translation/compilation/behavioral agreement and runtime cost—remain
valuable. Its numerical contents are not retained because the protocol cannot
be reconstructed as equivalent to the strict current protocol and incorrectly
marks `vmach` as successful.

The TASE-based revision preserves the evaluation logic but uses:

- 24 Git-tracked top-level programs;
- 23 strict PASS and one documented `vmach` Runtime failure;
- a common 23-program performance cohort;
- Combined+Fused at 8.881x--9.020x C time;
- 36.74%--37.59% reduction relative to Runtime-only;
- Static-first acceptance of 5/23 candidate allocations;
- explicit exploratory status for all three runs.

## 8. Statements requiring correction rather than inheritance

The following conference statements are not carried forward literally:

- Split Tree is described as implemented and central, but the audited legacy
  `SplitTreeOcaml.ml` is not connected to the translation and StaticSplit has
  no real benchmark hit.
- “all test cases”, “100% success”, and `vmach` success conflict with the strict
  23/24 result.
- the 1.70x performance figure uses an unrecoverable, different protocol.
- `Ptr<T>` ownership and length text predates Borrowed and Erased owners and the
  corrected allocation-range/cast representation.
- “safe by definition”, “one-to-one mapping”, “verified translation logic”,
  and equivalent broad claims exceed the available proof.
- the conference funding acknowledgment is not inherited; the authors have
  confirmed that the journal work received no external funding.
- a redrawn/adapted figure still requires a publisher-permission check.

These corrections preserve the technical subject while aligning the journal
version with the implementation, proof audit, and strict experimental record.

