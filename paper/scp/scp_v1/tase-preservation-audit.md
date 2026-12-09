# TASE-to-SCP preservation audit

## Scope and method

The unique textual base is `paper/clight2rustlight/main_final.tex` (1,045
lines). `tase-main-original-snapshot.tex` is an unchanged local snapshot.
`tase-core.tex` was mechanically extracted from original lines 182--846 and
`tase-implementation.tex` from lines 967--1023. The first file contains the
Introduction, Background/Related Work, Key Ideas, all pointer examples, the
framework overview, the four translation phases, Algorithm 1, and printing and
Runtime discussion. The second contains the original implementation appendix.
An Elsevier-only baseline (`baseline-tase.tex`) compiles these files before the
journal sections are included.

The original source contains 116 non-comment paragraph blocks. Seventy occur in
the extracted conference core and 10 further blocks occur in the extracted
implementation appendix. The omitted blocks are principally the obsolete
abstract/front matter, old evaluation, old short discussion/conclusion,
acknowledgments, bibliography plumbing, commented proof sketch, and the second
limitations appendix. The new journal paper does not claim byte-for-byte
identity: the factual corrections below are intentional and auditable.

## Section-level disposition

| TASE location | Disposition in `scp_v1` | Classification |
|---|---|---|
| Introduction, lines 182--227 | Retained in `tase-core.tex`; contribution paragraph corrected and journal extensions appended | preserved + factual correction |
| Background/Clight/Rustlight, 228--304 | Retained, including both syntax listings and the l-value/place comparison | preserved |
| Related Work, 305--321 | Retained; the false claim that production combines Split Trees with Runtime replaced by the implemented Runtime-first distinction | preserved + factual correction |
| Key Ideas and pointer mapping, 322--475 | Retained, including the TikZ pointer diagram, `Ptr<T>` motivation, dynamic-offset example, and three generated-code listings | preserved + current-Runtime correction |
| Mutable aliasing, 538--567 | All C, rejected/incorrect Rust, and `Ptr<T>` cases retained | preserved |
| Pointer arithmetic, 568--589 | All examples and ownership/offset explanation retained | preserved |
| Lifetime extension, 590--683 | All examples and reference-counting explanation retained | preserved |
| Array decay and safe initialization, 684--704 | Retained | preserved |
| Framework overview, 706--763 | Original workflow TikZ and narrative retained | preserved |
| Four translation phases and Algorithm 1, 764--840 | Retained; Algorithm remains pseudocode and is not described as a verbatim extraction | preserved |
| Printing and Runtime, 841--846 | Retained | preserved |
| Old evaluation, 847--933 | Replaced by `sec-evaluation.tex` because the 100% and 1.70x claims do not match the strict cohort/protocol | replaced for evidence validity |
| Old discussion/conclusion, 934--948 | Replaced by journal limitations/conclusion while retaining the Runtime-first system conclusion | replaced/extended |
| Old funding text, 949--952 | Replaced by the author-confirmed no-external-funding statement | factual correction |
| Implementation appendix, 967--1023 | Retained and moved before journal optimizations; Split Tree mapping and “verified” wording corrected | preserved + factual correction |
| Old limitations appendix, 1025--1043 | Superseded by `sec-limitations.tex`, which includes current trusted-boundary and proof limitations | replaced/updated |

## Formal objects and examples

The conference core contains exactly the same 17 active `figure`, `lstlisting`,
and `algorithm` environments as the corresponding extracted region of
`main_final.tex`: two TikZ figures, fourteen active code/syntax listings, and
Algorithm 1. No active conference figure, listing, algorithm, or syntax
definition in that region was silently removed. Commented alternative drafts
remain comments in the snapshot and are not counted.

## Necessary factual corrections

1. **Production Split Tree.** The conference prose said an improved Split Tree
   was implemented and used before Runtime fallback. Source audit shows
   `SplitTreeOcaml.ml` is a disconnected prototype. The journal paper retains
   the motivating static/dynamic-offset example but states that the production
   path is Runtime-first and general StaticSplit is not implemented.
2. **Runtime representation.** The owner description now admits Heap,
   Borrowed, Erased, and Null owners and owner-specific check order. The three
   fields `owner`, `offset`, and `len` remain the correct top-level structure.
3. **Correctness.** “One-to-one behavior,” “verified translation,” and general
   memory-safety wording were narrowed. Rocq type-checks the translation
   definition; it does not prove end-to-end semantic preservation. Runtime raw
   pointers, casts, lifetimes, FFI, the OCaml printer, and model correspondence
   remain trusted or unproved.
4. **Benchmark success.** The auditable tracked cohort is 24 top-level C
   programs: 23 strict passes and one `vmach` provenance failure, not 100%.
5. **Performance.** The historical TASE 1.70x table is not reused as a
   same-protocol baseline. The journal evaluation reports three exploratory
   runs on their common 23-program cohort.
6. **Funding.** The obsolete conference acknowledgment is not inherited; the
   author-confirmed declaration is “This research received no external
   funding.”

## Journal-only material

`sec-journal-static-first.tex`, `sec-journal-checked-optimizations.tex`, and
`sec-journal-refinement.tex` are new. They follow the complete conference
system description. `sec-evaluation.tex` supplies the new strict correctness
cohort, six-variant ablation, coverage, profiling, compile-cost, and validity
analysis. These sections are not represented as conference contributions.

## Publication-format changes

LNCS front matter, running heads, ORCID image macros, bibliography style, and
page-layout commands were replaced by `elsarticle` equivalents. Author order,
corresponding author, technical labels, code, equations, and algorithm content
were retained. These changes are format migration rather than technical edits.

