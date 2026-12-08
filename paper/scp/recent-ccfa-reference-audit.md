# 2025 CCF-A related-work reference audit

## Final manuscript selection

The submission-readability audit retained 16 of the 30 verified 2025 entries
in the rendered bibliography.  Retention required a concrete comparison with
Rust alias/ownership semantics, Rust verification, checked memory behavior,
pointer analysis, program translation, or compiler-correctness evidence:

- Rust semantics and verification: Tree Borrows, Thrust, Hybrid Rust
  Verification, From Linearity to Borrowing, Place Capability Graphs, and
  AutoVerus;
- memory and pointer reasoning: Dynamic Region Ownership, Invalidation
  Safety, Open-Program Memory Safety, Symbolic MRD, and selective
  object-sensitive pointer analysis;
- translation and compiler correctness: CompCertOC, Certified Compilers
  \`a la Carte, LLVM AArch64 translation validation, instruction-selection
  verification, and Program Skeletons.

The other 14 metadata-verified papers were removed from the manuscript's
citation graph because concurrency/weak-memory reclamation, Rust garbage
collection, information flow, resource analysis, compiler-bug empiricism,
WebGPU races, backward error explanation, generic symbolic-execution
infrastructure, MLIR dialect engineering, or incremental proof construction
did not materially support a claim or comparison in this paper.  The complete
30-paper metadata audit remains in the table below, while the submission
BibTeX file is trimmed to the 16 cited entries.  The final rendered
bibliography contains 31 entries in total (15 established references plus
these 16 recent works).

Access date: 2026-12-08 (Asia/Shanghai).

## Inclusion rule and authoritative sources

The 30 additions are full research articles published in the 2025 PLDI or
OOPSLA issues of *Proceedings of the ACM on Programming Languages*.  They were
selected only where their subject bears directly on Rust ownership or
verification, memory/pointer reasoning, compiler correctness, or automated
program translation.  Workshops, posters, student-research entries, companion
papers, and preprints were excluded.

- The official CCF software-engineering/systems/programming-languages list
  classifies both PLDI and OOPSLA as A-class venues:
  <https://www.ccf.org.cn/Academic_Evaluation/TCSE_SS_PDL/>.
- Official PLDI 2025 research-paper program:
  <https://pldi25.sigplan.org/track/pldi-2025-papers>.
- Official OOPSLA 2025 program and accepted-paper list:
  <https://2025.splashcon.org/track/OOPSLA>.
- Titles, author order, issue, pages, year, and DOI were cross-checked against
  ACM/Crossref metadata for ISSN 2475-1421.  The exact metadata used is encoded
  in `recent-ccfa-references.bib`; every DOI is an ACM DOI of the form
  `10.1145/...`.

## Added references

| No. | Venue | Paper | DOI |
|---:|:---:|---|---|
| 1 | PLDI | Tree Borrows | [10.1145/3735592](https://doi.org/10.1145/3735592) |
| 2 | PLDI | Thrust: A Prophecy-Based Refinement Type System for Rust | [10.1145/3729333](https://doi.org/10.1145/3729333) |
| 3 | PLDI | A Hybrid Approach to Semi-automated Rust Verification | [10.1145/3729289](https://doi.org/10.1145/3729289) |
| 4 | PLDI | CompCertOC: Verified Compositional Compilation of Multi-threaded Programs with Shared Stacks | [10.1145/3729276](https://doi.org/10.1145/3729276) |
| 5 | PLDI | Certified Compilers à la Carte | [10.1145/3729261](https://doi.org/10.1145/3729261) |
| 6 | PLDI | Destabilizing Iris | [10.1145/3729284](https://doi.org/10.1145/3729284) |
| 7 | PLDI | Dynamic Region Ownership for Concurrency Safety | [10.1145/3729313](https://doi.org/10.1145/3729313) |
| 8 | PLDI | Dynamic Robustness Verification against Weak Memory | [10.1145/3729277](https://doi.org/10.1145/3729277) |
| 9 | PLDI | Verifying General-Purpose RCU for Reclamation in Relaxed Memory Separation Logic | [10.1145/3729246](https://doi.org/10.1145/3729246) |
| 10 | PLDI | Verifying Lock-Free Traversals in Relaxed Memory Separation Logic | [10.1145/3729248](https://doi.org/10.1145/3729248) |
| 11 | PLDI | First-Class Verification Dialects for MLIR | [10.1145/3729309](https://doi.org/10.1145/3729309) |
| 12 | OOPSLA | From Linearity to Borrowing | [10.1145/3764117](https://doi.org/10.1145/3764117) |
| 13 | OOPSLA | Place Capability Graphs: A General-Purpose Model of Rust's Ownership and Borrowing Guarantees | [10.1145/3763122](https://doi.org/10.1145/3763122) |
| 14 | OOPSLA | A Refinement Methodology for Distributed Programs in Rust | [10.1145/3763119](https://doi.org/10.1145/3763119) |
| 15 | OOPSLA | AutoVerus: Automated Proof Generation for Rust Code | [10.1145/3763174](https://doi.org/10.1145/3763174) |
| 16 | OOPSLA | Garbage Collection for Rust: The Finalizer Frontier | [10.1145/3763179](https://doi.org/10.1145/3763179) |
| 17 | OOPSLA | An Empirical Study of Bugs in the rustc Compiler | [10.1145/3763800](https://doi.org/10.1145/3763800) |
| 18 | OOPSLA | Automatic Linear Resource Bound Analysis for Rust via Prophecy Potentials | [10.1145/3720492](https://doi.org/10.1145/3720492) |
| 19 | OOPSLA | Carapace: Static–Dynamic Information Flow Control in Rust | [10.1145/3720427](https://doi.org/10.1145/3720427) |
| 20 | OOPSLA | Memory-Safety Verification of Open Programs with Angelic Assumptions | [10.1145/3763090](https://doi.org/10.1145/3763090) |
| 21 | OOPSLA | A Lightweight Type-and-Effect System for Invalidation Safety | [10.1145/3763144](https://doi.org/10.1145/3763144) |
| 22 | OOPSLA | Compositional Symbolic Execution for the Next 700 Memory Models | [10.1145/3763151](https://doi.org/10.1145/3763151) |
| 23 | OOPSLA | Symbolic MRD: Dynamic Memory, Undefined Behaviour, and Extrinsic Choice | [10.1145/3721089](https://doi.org/10.1145/3721089) |
| 24 | OOPSLA | Translation Validation for LLVM's AArch64 Backend | [10.1145/3763147](https://doi.org/10.1145/3763147) |
| 25 | OOPSLA | Scaling Instruction-Selection Verification against Authoritative ISA Semantics | [10.1145/3764383](https://doi.org/10.1145/3764383) |
| 26 | OOPSLA | Towards a Theoretically-Backed and Practical Framework for Selective Object-Sensitive Pointer Analysis | [10.1145/3763111](https://doi.org/10.1145/3763111) |
| 27 | OOPSLA | Incremental Certified Programming | [10.1145/3763068](https://doi.org/10.1145/3763068) |
| 28 | OOPSLA | Revealing Sources of (Memory) Errors via Backward Analysis | [10.1145/3720486](https://doi.org/10.1145/3720486) |
| 29 | OOPSLA | SafeRace: Assessing and Addressing WebGPU Memory Safety in the Presence of Data Races | [10.1145/3763075](https://doi.org/10.1145/3763075) |
| 30 | PLDI | Program Skeletons for Automated Program Translation | [10.1145/3729287](https://doi.org/10.1145/3729287) |

## Scope note

These papers are not all direct C-to-Rust translators.  The manuscript cites
them in three explicitly delimited roles: Rust semantic/verification context,
memory and pointer-analysis context, and verified-compilation context.  It does
not treat them as baselines for the performance evaluation or claim that their
theorems apply to Clight2Rust.

## PACMPL pagination note

PACMPL exposes two compatible locators for some articles.  For example,
``Program Skeletons for Automated Program Translation'' is identified by ACM
as volume 9, PLDI, Article 184, 25 pages, while the Crossref record for the
same DOI (`10.1145/3729287`) gives the continuous issue pagination 920--944.
The BibTeX record retains both forms: `articleno = 184`, `numpages = 25`, and
`pages = 920--944`.  The active Elsevier BibTeX style renders the continuous
pages and ignores the supplemental article-number fields.
