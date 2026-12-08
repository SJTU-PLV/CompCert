# TASE→SCP content reuse audit

Audit date: 2026-12-05. Conference source: `paper/clight2rustlight/main_final.tex`.
Journal sources: `paper/scp/main.tex` and `paper/scp/submission/main.tex`.

## Inventory

The active conference source contains **2 figures**, **14 listings**, **1
algorithm**, and **1 results table**. Its key formal/mathematical material falls
into four families: the CompCert block/offset pointer model; the Clight and
Rustlight expression/place syntax; the `Ptr<T>` owner/offset/bound view; and the
expression/statement/function/program translation decomposition. Commented-out
figures, algorithms, and listings are not counted.

## Ordered disposition

| Conference location/material | Purpose | Existing SCP counterpart | Current accuracy | Conference contribution? | Reading value | Disposition and reason |
|---|---|---|---|---|---|---|
| Background: Clight block/offset `(b,delta)` | Explains provenance and arithmetic | Background and Runtime sections | Accurate with qualifications | Yes | High | **MERGE**: retain the explanation; avoid claiming all C pointer operations are defined. |
| Listings: Clight and Rustlight expression grammars | Exposes place/value mismatch | Baseline prose only | Constructors have evolved but core distinction remains | Yes | High | **ADAPT**: add a shorter constructor-level running example checked against `Rustlight.v`, rather than reproducing two long grammars. |
| Figure: C pointer to `Ptr<T>` fields | Explains owner/offset/bound split | Runtime owner table and tuple definition | Old `Rc<RefCell<...>>` picture is incomplete for Borrowed/Erased/Null | Yes | Medium | **MERGE/OMIT FIGURE**: current owner table is more accurate; retain the conceptual explanation, not the obsolete concrete diagram. |
| Dynamic-offset C/Scylla/Runtime listings | Motivates fallback | Background spectrum and Static-first fallback | Scylla comparison and “100% Safe Rust” conclusion are overstated | Yes | Medium | **OMIT** as code; preserve only the conservative-fallback motivation with the current limitations. |
| Critical scenario 1: pointer cloning and aliasing | Motivates shared allocation identity | Runtime owner discussion | Concept valid; example uses obsolete `alloc/as_mut` API | Yes | Medium | **MERGE** conceptually; do not copy stale code. |
| Critical scenario 2: heap pointer arithmetic | Separates ownership from current offset | Runtime cast/liveness discussion | Concept valid; concrete `Ptr::alloc` API is stale | Yes | High | **MERGE** prose; current Runtime section supplies the accurate API boundary. |
| Critical scenario 3: lifetime extension | Motivates owning keepalive | Runtime liveness discussion | Only conditionally accurate across owner classes | Yes | Medium | **ADAPT** as owner-specific liveness explanation; omit universal claim. |
| Array decay/cast listing | Shows stack-array pointer view | Runtime cast subsection | Old `ArrayPtrCastExt`/`from_raw_parts` code and length semantics are obsolete | Yes | Medium | **OMIT** listing; current cast/Erased-owner account supersedes it. |
| Figure: end-to-end workflow | Locates CompCert, translation, printer, Runtime, rustc | No single full system overview | Skeleton remains valid but omits all journal analyses and proof boundary | Yes | Very high | **ADAPT**: substantially redraw as `system-architecture.tex`, adding StaticAccessAnalysis, Required Range, Access Decision, native paths, Runtime fallback, checked optimizations, and the unconnected Split-Tree prototype. |
| Algorithm: `transl_expr` pseudocode | Explains recursive lowering | Baseline prose names real functions | Pseudocode constructor names and direct `offset/load` mapping no longer faithfully describe the actual place/value pipeline | Yes | Medium | **OMIT** algorithm; replace with concise source-linked prose and a constructor-level example. |
| Four translation phases | Organizes expression, statement, function, program translation | Baseline section | Accurate after renaming to actual functions and removing verified-pass implication | Yes | High | **MERGE**: existing SCP baseline already incorporates this organization. |
| Conference correctness table / “100%” claim | Reports old benchmark outcome | Strict current evaluation | Contradicted by current tracked cohort and `vmach` | Yes | Historical only | **OMIT** from current results; discuss only as corrected historical evidence. |
| Conference 1.70x result | Old performance report | Dedicated comparison subsection | Protocol/runtime provenance incomplete and aggregation differs | Yes | Historical only | **OMIT** from current result tables; retain only the bounded non-comparability audit. |
| Discussion/limitations | States support restrictions | Current limitations section | Several old claims are too strong | Yes | High | **ADAPT** only accurate limitations; explicitly retain missing end-to-end theorem, trusted Runtime, provenance failure, and unimplemented StaticSplit. |

## Material added in P0-3O

1. A new editable architecture figure, adapted from but substantially extending
   the conference workflow. It separates implemented stages and trusted/proof
   boundaries and explicitly marks Split Tree as unconnected.
2. A three-level running example: C source, abbreviated actual Rustlight
   constructors, and abridged generated-Rust access pattern. Each level states
   whether it is source, constructor schematic, or generated-code abridgement.
3. Explicit prose connecting the conference pipeline to the journal's
   Static-first, Runtime-fallback, scoped-access, and fused-access stages.

## Copyright and provenance

The new architecture figure is generated from repository-owned TikZ source and
is a substantial redraw, not a byte-for-byte reproduction. The manuscript cites
the TASE article and labels the figure as adapted. The final TASE proceedings
copyright, DOI/pages, and any publisher-specific reuse permission remain
**REQUIRES AUTHOR/PUBLISHER CONFIRMATION**. No conference result table or old
performance figure is reproduced.
