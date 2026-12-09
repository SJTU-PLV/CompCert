# Cover letter draft

**To the Editors of Science of Computer Programming**

Dear Editors,

Please consider our manuscript, **“Clight2Rust: A Lightweight Clight-to-Rust
Translation Framework with a Checked Pointer Runtime and Hybrid
Optimizations,”** for publication in *Science of Computer Programming*.

This article extends our conference paper, “Clight2Rust: Translating a Subset
of C into Safe Rust with a Small Trusted Runtime,” presented at TASE 2026 and
published in LNCS 16697 (DOI: 10.1007/978-3-032-30693-7_4). The conference
paper introduced the overall Clight2Rust translator, the Rocq-defined
Clight-to-Rustlight translation, the Rustlight representation, the `Ptr<T>`
checked Runtime, printer/library integration, and the initial system
evaluation. These components remain the technical foundation of the submitted
article and are cited explicitly.

The journal manuscript adds four substantive groups of results. First, it
introduces conservative Static-first representation selection with complete
Runtime fallback. Second, it adds scoped structure access and fused checked
pointer access while retaining the Runtime's bounds, alignment, byte-range,
and dynamic-borrow checks. Third, it gives a capture-aware abstract semantics,
including a counterexample to unrestricted closure-based fusion and
machine-checked conditional local refinement for the authorized subset. This
is deliberately not presented as an end-to-end compiler-correctness proof.
Fourth, it provides strict cohort accounting, coverage and profiling evidence,
and a six-configuration ablation repeated on a common 23-program performance
cohort. All three performance runs are reported as exploratory.

The compiler and research artifact are available at the immutable commit
https://github.com/SJTU-PLV/CompCert/tree/2ac7e7b974340aadb510940dfad0b112fd3ca33b.
The historical performance implementation is preserved at
https://github.com/SJTU-PLV/CompCert/tree/381a7233bdf0543752e3803dd115d88094c6bdde.
Raw experimental archives will be uploaded as reviewer supplementary material.

The manuscript clearly identifies the material and technical foundation
inherited from the conference publication. Before submission, all authors must
confirm that the manuscript is not under consideration elsewhere and approve
the submission declarations. The authors will also provide any permissions
required for material adapted from the conference version.

Sincerely,

Yuting Wang, corresponding author  
John Hopcroft Center for Computer Science, School of Computer Science  
Shanghai Jiao Tong University  
yuting.wang@sjtu.edu.cn

