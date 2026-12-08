# SCP format-compliance report

Access date for online policy checks: **2026-12-05**.

## Result summary

| Check | Status | Evidence / remaining action |
|---|---|---|
| Elsevier LaTeX class | **PASS** | Uses the official `elsarticle.cls` (2026/01/09, v3.5) in `preprint,10pt` mode and `elsarticle-num.bst`. |
| Journal/front matter | **PASS** | Journal name, title, authors, affiliation, corresponding-author marker, abstract, and six keywords use `elsarticle` front matter. Final all-author approval is tracked outside the PDF. |
| Conference extension disclosure | **PASS** | Disclosed in the title note and Introduction; the reference now records LNCS 16697, pages 55--72, publication year 2027, and DOI `10.1007/978-3-032-30693-7_4`. Figure-reuse permission remains an author/publisher check. |
| Abstract and performance claims | **PASS** | Reports 23/24 tested agreement, the documented `vmach` failure, 8.881--9.020x C time, 36.74--37.59% relative reductions, exploratory status, and the local proof boundary. |
| Figures and tables | **PASS** | All four figures and eight tables render; the 23-program detail table uses two panels on one portrait page. No table or figure is clipped. |
| Citations/references | **PASS** | Final build has no undefined citations or references. Bibliographic accuracy remains governed by the existing paper audit; the TASE entry is explicitly provisional. |
| Visual pagination | **PASS** | All 33 pages were rendered and inspected. No blank/orphan page or severe collision remains. |
| LaTeX diagnostics | **PASS** | `latexmk` succeeds; no LaTeX error or overfull box remains. Non-fatal underfull warnings persist in narrow table cells and URLs. |
| Flat Editorial Manager source | **PASS** | Every required TeX/Bib/BST/class file is at the ZIP root; section/table/figure inputs have no subdirectory dependency. |
| Independent archive build | **PASS after packaging** | See `zip-build-verification.txt` for the clean-directory build result and checksums. |
| Highlights | **PASS** | `highlights.txt` contains five items; every item is at most 85 characters. |
| Graphical abstract | **UNVERIFIED** | No SCP-specific mandatory requirement was found in the public guide. Confirm the chosen article type in Editorial Manager. |
| Hard page limit | **NO LIMIT VERIFIED** | No hard page limit for an ordinary SCP Research Article was found in the public guide. The review manuscript is 33 pages in `elsarticle` preprint layout. |
| Funding / CRediT / competing interest / GenAI disclosure | **PASS** | All four statements use author-provided facts and appear before the references; no internal placeholder remains in the PDF. |
| Artifact DOI / public URL | **PENDING_ARCHIVE** | Insert after archival deposit. |

## Official sources consulted

- SCP Guide for Authors: <https://www.sciencedirect.com/journal/science-of-computer-programming/publish/guide-for-authors>
- Elsevier LaTeX instructions: <https://www.elsevier.com/researcher/author/policies-and-guidelines/latex-instructions>
- Elsevier manuscript preparation: <https://www.elsevier.com/publishing/publish-in-a-journal/manuscript-preparation>
- Elsevier CRediT statement guidance: <https://www.elsevier.com/researcher/author/policies-and-guidelines/credit-author-statement>
- Elsevier generative-AI policy: <https://www.elsevier.com/about/policies-and-standards/generative-ai-policies-for-journals>

Official pages do not establish that a graphical abstract is mandatory for this
specific article type, nor a hard Research Article page limit. Those items remain
subject to the live Editorial Manager workflow rather than being invented here.
