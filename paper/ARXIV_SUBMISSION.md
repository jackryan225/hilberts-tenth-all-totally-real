# arXiv submission checklist: totally-real-h10

Prepared 11 December 2026. Nothing has been submitted. Jack submits after review.

## Metadata

- **Title:** Diophantine Definition of the Integers in Every Fixed Totally Real Number Field
- **Author:** Jack Ryan (author field lists no AI systems; AI use is disclosed in the "Use of AI" section of the paper)
- **Primary category:** `math.NT`
- **Cross-list:** `math.LO`
- **MSC 2020:** 11U05 (primary); 11G05, 11R80, 03D35
- **License:** CC BY 4.0 (matches `paper/` in the repository LICENSE)
- **Date in the paper:** "1 December 2026 (revised 11 December 2026)". Keep the original date.

## Abstract

- The arXiv limit is 1,920 characters. The abstract below is **1,734 characters** (TeX source, whitespace collapsed). It renders to about 1,610.
- It has no `\cite`, so it can be pasted as is. arXiv accepts the `$...$` math.
- Paste from the `abstract` environment of `totally-real-h10.tex`. Re-count if you edit it (`python3` one-liner: collapse whitespace, then `len`).

## Comments field (suggested, edit as needed)

> 41 pages. v1 posted 1 December 2026 as Hexagon 2612.00096v1 (doi:10.5281/zenodo.24714354). This version adds Corollary 1.3 (degree four, all unital subrings, via Bhargava-Burungale arXiv:2612.08971 Prop. 4.3), Theorem 1.4 and Section 8 (an alternative deduction from Bhargava-Burungale's height bound), a comparison with arXiv:2612.08971, and minor corrections. Lean 4 companion: https://github.com/jackryan225/hilberts-tenth-all-totally-real

## Before uploading

- [ ] **pdfLaTeX check.** arXiv builds with pdfLaTeX. Locally the PDF was built with Tectonic (XeTeX engine), and `pdflatex` is not installed here. Before upload, build once with TeX Live `pdflatex` (twice, for references) or use arXiv's preview, and confirm 0 errors and 0 undefined references. The source is pure ASCII. It uses only `amsart`, `amsmath`, `amssymb`, `amsthm`, `mathrsfs`, `microtype`, `xurl`, `hyperref`, all standard in TeX Live.
- [ ] Upload only `totally-real-h10.tex`, since the bibliography is inline (no `.bib` or `.bbl` needed). Do not upload the technical note in the same submission.
- [x] **Jaswal 30 November citation** `[Jas26C]`: exact title verified from Zenodo record `10.5281/zenodo.24674014` (*"$\mathbb{Z}$ is Diophantine in every totally real cubic field"*) and entered in `totally-real-h10.tex`.
- [ ] **Use of AI section:** consider naming the specific tools (as on the Hexagon record of v1) and the roles they played. The current text is accurate but generic.
- [x] **Lean status (§1.5, checked 11 December 2026 on `formalization-dec2026`):** 51 modules (47 `TotallyRealH10` + 4 `EtaleNorm`), 19,545 lines, 991 theorems/lemmas, 3,114 kernel declarations. `lake build`: 8,976 jobs, exit 0, no errors, no `sorry`. `lake env lean Check/AxiomsSweep.lean`: 3,114 declarations checked, axioms used `{propext, Classical.choice, Quot.sound}`, 0 violations. `lake env leanchecker TotallyRealH10`: exit 0 (88 s); `EtaleNorm`, `NormBaseChange`, `LocalNorm`, `QuadraticComparison`: exit 0. Before submitting, re-run these three commands if any Lean file changes.
- [x] **Lean scope wording:** §1.5 says that `theorem_1_1_master` (and `theorem_1_1_full_master` for the degree-four, all-subrings form) derives the Lean statement of Theorem 1.1 from `External.ExternalInputs` (frozen) and `ResidualClassicalGlue K` (rank-one CM basis of Theorem 2.3, premises of Theorems 6.2 and 7.1), and that the development does not by itself give a machine-checked proof. Keep this wording if the README or note changes.
- [x] Theorem 1.1 is not called "conditional" anywhere (in the abstract, comments or listing).
- [x] `paper/` (tex, pdf, this file, the technical note) is committed on branch `formalization-dec2026`. Merge to `main` and push only after Jack's final sign-off.

## Changes in this revision (for reference)

- Manuscript math & citation fixes:
  - valuation ring of the completion `O_{K_w}` in the proof of Prop. 5.2;
  - Silverman IV, Prop. 2.3(a);
  - Fisher Lemma 2.4 (general) vs Lemma 1.1 (comparison);
  - Remark 5.3 now concerns only arbitrary lifts in `K ⊗ F`;
  - complex-field remark (the degree drops to 2 when `ζ_3 ∈ K`).
- Abstract and intro repositioned around the rational-witness route. The new §1.2 and Remark 1.5 cover the Lemma A.3 convergence.
- Corollary 1.3: degree ≤ 4, all unital subrings, integer witnesses. It cites BB Prop. 4.3 and the Lean module `Sec7_DegreeFourAndSubrings`.
- Theorem 1.4 and §8: deduction from BB Prop. 2.1:
  - Deep poles above `S`.
  - `p_*` and `P'` split in `T·H'`.
  - `f ∈ Z[X]`, `y ∈ Z`.
  - `K = Q` by descent.
- Bibliography additions: `[BB26b]` arXiv:2612.08971, `[BB26c]` (BBph), `[Jas26C]`, `[KMMSY]`, `[KP27]` Koymans–Pagano JAMS, `[OAI26]` (conjugate-curve comparison, credited together with Sun as in BB-Q §1).
- New sections: Lean status (honest scope), revision note, Use of AI.
- Final Lean sync: §1.5 lists the pure-Mathlib modules, the `Wave3_*` derivations from `ExternalInputs`, `Wave4_FinalAssembly` (master theorems, Prop. 4.1 tube from `ExternalInputs` alone) and the axiom sweep / `leanchecker` results. The technical note's Lean paragraph matches (still 4 pages).
