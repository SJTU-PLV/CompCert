# Final targeted revision summary

This pass is limited to the four requested presentation and attribution issues.
The Abstract, title, authors, translation algorithms, Runtime/optimization
descriptions, proof claims, experimental values, commit URLs, and source
artifacts were not changed.

| Location | Before | After | Reason |
|---|---|---|---|
| `tase-core.tex:116--153` | Listings 1 and 2 were placed side by side in two `0.48\textwidth` minipages using the global `\scriptsize` listing font. Long Rocq constructors wrapped repeatedly. | The complete Clight and Rustlight syntax listings are stacked vertically at full text width, use `\footnotesize`, and are each kept together as a float. Captions, labels, numbering, constructors, and cross-references are unchanged. | Improve datatype readability without shrinking the font or simplifying either language definition. Rendered page 5 confirms that both listings are complete and unsplit. |
| `tase-core.tex:78--83` | “Implementation and Strict Evaluation” directly presented the latest 24/23/`vmach` result alongside the original system contributions. | “Implementation and Evaluation” first states the CompCert implementation and C/Rust comparison, then explicitly says that the **journal version revisits** the evaluation using the defined 24-program tracked set. | Prevent the journal re-evaluation from being mistaken for the original conference experiment while retaining the TASE implementation contribution. |
| `tase-core.tex:816--819` | “To produce Rust source code from Rustlight. We design an OCaml printer ...” | “To generate Rust source code from Rustlight, we use an OCaml printer (`PrintRustlight.ml`) that traverses the Rustlight AST and handles control-flow constructs, module imports, indentation, and formatting.” | Repair an incomplete sentence and describe the printer consistently with the implementation. |
| `tase-core.tex:180` | “Subsequent research focus ...” | “Subsequent research focuses ...” | Subject--verb agreement. |
| `tase-core.tex:540` | “manage the ownership allocated memory” and capitalized “Undefined Behavior”. | “manage ownership of allocated memory” and “undefined behavior”. | Repair an obvious missing preposition and normal prose capitalization. |
| `sec-evaluation.tex:28--35` | The setup named the ignored `example.c`, the clean worktree, the old fixed-count gate, and the gate repair in detail. | The text retains the 24 tracked sources, the additional ignored source in two historical archives, `vmach` exclusion, the common 23-program intersection, no cross-run pairing, unchanged raw archives, and points to the Artifact Guide for the file-level audit and expected-set gate. | Keep the cohort difference auditable while moving internal development detail out of the research narrative. |
| `sec-evaluation.tex:93--97` | The results paragraph repeated the name and short duration of `example` and the detached-worktree history. | It states that the first two original 24-program aggregates include the additional ignored source, remain unchanged, and that the reported common-cohort results are the like-for-like comparison. | Preserve the statistical distinction without repeating the development chronology. |
| `sec-evaluation.tex:106--118` | The TASE comparison reconstructed a candidate one-shot driver, the `-O2`/`-O3` history, and a plausible restored Runtime revision in the body. | The body retains the 1.70× arithmetic mean, the approximately 1.58× geometric mean, the absence of bound sample-level records and exact Runtime/executable, missing repetition/order/uncertainty information, insufficient optimization records, and the conclusion that the protocols are not directly comparable. Full provenance remains in the Artifact Guide. | Preserve every reason needed for the non-comparability conclusion while removing repository-forensics detail from the paper. |
| `sec-limitations.tex:47--68` | The limitations repeated the ignored example, candidate driver conflict, and historical recovery process. | The section retains 24 tracked/23 passing/`vmach`, common 23-program cohort, exploratory status, background-load and startup/I/O effects, fixed-input/external-validity limits, unavailable exact Runtime and samples, insufficient protocol records, and non-comparability with 1.70×. It cross-references the Artifact Guide for audit details. | Avoid duplication without weakening any empirical limitation. |
| `tase-core.tex:242--250` | The CompCert block identifier $b$ was described as an “owning handler” that manages a memory lifecycle. | A CompCert pointer is described as a memory block identifier $b$ plus offset $\delta$; the block identifies the allocation and the offset identifies a relative position. | Correct the role of the CompCert memory block identifier and remove the misleading ownership analogy. |
| `tase-implementation.tex:14--16` | “This Coq module(`Clight2Rustlight.v`) implements the core logic ...” | “The Rocq module `Clight2Rustlight.v` defines the core translation from Clight to Rustlight. Its `trans_program` function traverses the Clight AST.” | Repair punctuation and distinguish a Rocq translation definition from a general implementation claim. |

## Verification performed

- Elsevier `elsarticle` build completed with no undefined citation or reference.
- Listings 1 and 2 were rasterized and visually inspected at 160 dpi.
- Modified Introduction, §4.2, Evaluation, and Limitations pages were rendered
  and inspected for clipping, overlap, and pagination.
- All published performance values and confidence intervals were checked to
  remain unchanged in `main.tex`, `sec-evaluation.tex`, and
  `tbl-six-variant-results.tex`.
- The named review PDF and flat source ZIP were regenerated, and the ZIP was
  compiled independently in a fresh directory.
