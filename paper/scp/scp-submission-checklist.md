# SCP submission checklist

## Completed

- [x] Submission Research Artifact frozen at `885a797d0461965829ffed83ab71c31e6af48b54` / `scp-submission-artifact-v1`.
- [x] Historical performance artifact kept separate at `381a7233bdf0543752e3803dd115d88094c6bdde` / `scp-fused-ablation-v1`.
- [x] Correctness wording uses 24 tracked programs: 23 PASS and one documented `vmach` failure.
- [x] Performance wording uses the common 23-program cohort and labels all three runs exploratory (`formal_results=false`).
- [x] Abstract, Introduction, Evaluation, Conclusion, limitations, claim map, tables, and raw-data reanalysis agree.
- [x] Conference extension is cited and disclosed in the manuscript and cover-letter draft.
- [x] Keywords, highlights, data/code statement, artifact manifest, reproduction guide, and advisor note exist.
- [x] LaTeX builds without undefined citations or references.
- [x] Funding, CRediT, competing-interest, and generative-AI declarations are
  populated with author-provided facts; no internal placeholder remains in the
  manuscript.

## Must complete before submission

- [ ] Obtain final all-author approval of the author metadata and submission
  action using `submission/author-confirmation-checklist.md`.
- [x] Replace the accepted-paper placeholder with LNCS 16697, pages 55--72,
  publication year 2027, and DOI `10.1007/978-3-032-30693-7_4`.
- [ ] Confirm the copyright/permission treatment for the architecture figure
  adapted from the TASE paper.
- [x] Migrate a copy to the current Elsevier `elsarticle` format and flatten the submission bundle because Editorial Manager does not support LaTeX subfolders.
- [ ] Deposit the artifact in an approved persistent repository and insert its public URL/DOI, or agree with the editor on reviewer-only supplementary delivery.
- [ ] Obtain every author's approval and confirm the manuscript is not under consideration elsewhere.

## Recommended before submission

- [ ] Advisor review of the novelty story, proof boundary, and whether the exploratory performance evidence is sufficient.
- [ ] Native-speaker/technical English pass after template migration.
- [ ] Confirm in Editorial Manager whether Highlights and a graphical abstract are requested for the selected research-article type; a graphical abstract is not currently treated as mandatory.
- [x] Create a flattened source archive and test it in a clean TeX environment.
- [ ] Consider, but do not make submission contingent on, a controlled performance replication.

## Future work, not submission blockers

- End-to-end Clight-to-generated-Rust semantic preservation.
- Mechanized correspondence for the actual Rust runtime and OCaml printer.
- General StaticSplit/alias analysis and pointer/integer provenance support.
- Broader benchmarks, inputs, platforms, and profiler-supported attribution.
