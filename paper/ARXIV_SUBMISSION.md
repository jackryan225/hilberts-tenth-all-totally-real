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

> 40 pages. v1 posted 1 December 2026 as Hexagon 2612.00096v1 (doi:10.5281/zenodo.24714354). This version adds Corollary 1.3 (degree four, all unital subrings, via Bhargava-Burungale arXiv:2612.08971 Prop. 4.3), Theorem 1.4 and Section 8 (an alternative deduction from Bhargava-Burungale's height bound), a comparison with arXiv:2612.08971, and minor corrections. Lean 4 companion: https://github.com/jackryan225/hilberts-tenth-all-totally-real

## Before uploading

- [ ] **pdfLaTeX check.** arXiv builds with pdfLaTeX. Locally the PDF was built with Tectonic (XeTeX engine), and `pdflatex` is not installed here. Before upload, build once with TeX Live `pdflatex` (twice, for references) or use arXiv's preview, and confirm 0 errors and 0 undefined references. The source is pure ASCII. It uses only `amsart`, `amsmath`, `amssymb`, `amsthm`, `mathrsfs`, `microtype`, `xurl`, `hyperref`, all standard in TeX Live.
- [ ] Upload only `totally-real-h10.tex`, since the bibliography is inline (no `.bib` or `.bbl` needed). Do not upload the technical note in the same submission.
- [ ] **Jaswal 30 November citation** `[Jas26c]`: the exact title is not recorded in the hub. Fill it in from the Zenodo record `10.5281/zenodo.24674014`. The current entry reads "preprint on totally real cubic fields and their Galois closures".
- [ ] **Use of AI section:** consider naming the specific tools (as on the Hexagon record of v1) and the roles they played. The current text is accurate but generic.
- [ ] **Lean status:** before submitting, check that the six modules named in §1.5 still build with no `sorry` and no custom axioms (`Sec2_SelmerLinearAlgebra`, `Sec4_TubeArithmetic`, `Sec5_BBGateCertificate`, `Sec6_ZinEisenstein`, `Sec7_NumeratorIdealNorm`, `Sec7_DegreeFourAndSubrings`). Add any module finished later only after it builds. `Sec5_MahlerLiftGenuine` and `External.lean` were still in progress on 11 December and are not claimed.
- [ ] Theorem 1.1 must not be called "conditional" anywhere (in the abstract, comments or listing). It is not.
- [ ] Commit `paper/` (tex, pdf, this file, the technical note) on `formalization-dec2026` after review. The commit has not been made.

## Changes in this revision (for reference)

- P1-A fixes:
  - valuation ring of the completion `O_{K_w}` in the proof of Prop. 5.2;
  - Silverman IV, Prop. 2.3(a);
  - Fisher Lemma 2.4 (general) vs Lemma 1.1 (comparison);
  - Remark 5.3 now concerns only arbitrary lifts in `K ⊗ F`;
  - complex-field remark (the degree drops to 2 when `ζ_3 ∈ K`).
- Abstract and intro repositioned around the rational-witness route. The new §1.2 and Remark 1.5 cover the Lemma A.3 convergence.
- Corollary 1.3: degree ≤ 4, all unital subrings, integer witnesses. It cites BB Prop. 4.3 and the Lean module `Sec7_DegreeFourAndSubrings`.
- Theorem 1.4 and §8: deduction from BB Prop. 2.1 (Theorem F of P1-D).
  - Deep poles above `S`.
  - `p_*` and `P'` split in `T·H'`.
  - `f ∈ Z[X]`, `y ∈ Z`.
  - `K = Q` by descent.
- Bibliography additions: `[BB26b]` arXiv:2612.08971, `[BB26c]` (BBph), `[Jas26c]`, `[KMMSY]`, `[KP27]` Koymans–Pagano JAMS, `[OAI26]` (conjugate-curve comparison, credited together with Sun as in BB-Q §1).
- New sections: Lean status (honest scope), revision note, Use of AI.
