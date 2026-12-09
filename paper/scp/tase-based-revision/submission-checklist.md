# SCP submission checklist

## Completed in this package

- [x] TASE system retained as the technical backbone; journal additions are
  separately identified.
- [x] Author order, affiliation, corresponding author, and email match the
  TASE source.
- [x] Funding, CRediT, competing-interest, AI-use, and Data/Code Availability
  statements are present without internal placeholders.
- [x] Correctness denominator is 24 Git-tracked top-level programs: 23 PASS and
  one documented `vmach` failure.
- [x] Performance denominator is the common 23-program cohort; all three runs
  are marked exploratory and `formal_results=false`.
- [x] Full immutable GitHub URLs are printed in the manuscript.
- [x] Historical TASE 1.70× is not used as a same-protocol baseline.
- [x] StaticSplit is described only as unimplemented future work.
- [x] End-to-end semantic preservation is not claimed.
- [x] Source ZIP can be compiled independently with the included class/style
  and bibliography files.

## Authors must complete before submission

- [ ] All authors approve the final manuscript, author order, declarations,
  cover letter, and submission.
- [ ] Check the signed Springer Nature LTP/CTS for the conference chapter.
- [ ] Use RightsLink and/or `bookpermissions@springernature.com` to clear the
  two adapted figures and any algorithm/listing reuse that the agreement does
  not already authorize; retain written licences and add the exact required
  credit lines.
- [ ] Confirm that the publisher's final bibliographic year (2027 for the LNCS
  chapter, conference name TASE 2026) is used consistently in submission
  metadata.
- [ ] Upload `paper/scp/final-submission/Clight2Rust_SCP_Performance_Data.zip`
  as **reviewer supplementary material**. It is not delivered merely because
  the local ZIP exists.
- [ ] Upload the flat LaTeX source ZIP and final PDF generated from the same
  source revision.
- [ ] Complete any Elsevier submission-system fields not represented in the
  manuscript (author accounts, classifications, suggested reviewers, and
  mandatory declarations).

## Attachment inventory

1. `Clight2Rust_SCP_TASE_Based_Revision.pdf`
2. `Clight2Rust_SCP_TASE_Based_Revision_Source.zip`
3. `Clight2Rust_SCP_Performance_Data.zip` (from `../final-submission/`; upload
   separately as reviewer supplementary material)
4. `cover-letter-draft.md`
5. `tase-reuse-rights-audit.md`
6. `original-technical-fidelity-audit.md`
7. `advisor-structure-note-zh.md`

## Known limitations disclosed in the paper

- No end-to-end semantic-preservation theorem.
- Local fused-access refinement is abstract-model-only and conditional.
- `vmach` exposes pointer/integer provenance and source-UB limitations.
- Static-first coverage is conservative; StaticSplit is not implemented.
- Performance runs are full-scale but exploratory rather than controlled
  `formal_results=true` experiments.

