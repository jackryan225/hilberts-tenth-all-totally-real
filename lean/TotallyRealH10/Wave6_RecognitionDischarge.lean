import TotallyRealH10.Wave4_FinalAssembly

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Wave 6 (3A): discharging atomic fields of `RecognitionInputs`

Content of the atomic fields of `Wave5_RecognitionElimination.RecognitionInputs`, proved from
Mathlib and `External.ExternalInputs` (no `sorry`, no axiom beyond `propext`,
`Classical.choice`, `Quot.sound`). The file imports only `Wave4_FinalAssembly` (the sole import
of `Wave5_RecognitionElimination`), so the statements are written in the exact shape of the
fields rather than as a term of `RecognitionInputs`.

* `c0_fields` (`c0`, `c0_ne`, `c0_ker`): for any finite set `SF` of places with
  `v(B) = v(3) = 1`, a nonzero `c₀` with `[c₀]P` in the kernel of reduction at every place of
  `SF`. One place: pigeonhole on the finite residue ring `𝓞 F ⧸ w` (`exists_zsmul_inKer`,
  pure Mathlib; reduction respects subtraction by the explicit chord-tangent computation
  `inKer_sub_of_congr`, using smoothness of `y² + By = x³` mod `w`). Several places:
  product of the one-place multiples, the kernel being `ℤ`-stable by `X.classical.formalLog`.
* `p0_fields` (`p0`, `two_le_p0`, `S`, `S_card`, `S_norm`, `SF`, `SF_above`, `SF_good`,
  `SF_all`): a prime `p₀ > N` (any `N`) split completely in `K`, with `[K:ℚ]` places of
  norm `p₀`, and the places of `F` above it, all with `v(B) = v(3) = 1`.
  `X.classical.chebotarev` for the Galois closure of `K/ℚ` (`galClosure`) and the trivial class
  gives infinitely many unramified primes with trivial Frobenius (`exists_split_prime`);
  `split_of_trivial_frob` turns this into "every place above `q` has norm `q` and `q ∉ 𝔮²`"
  (Galois transitivity `Ideal.exists_comap_galRestrict_eq`, roots of `X^q - X`), and
  `card_placesAbove_of_split` counts them (`(q) = ∏ 𝔮`, `N((q)) = q^[K:ℚ]`).
-/

namespace TotallyRealH10.Wave6_RecognitionDischarge

open IsDedekindDomain NumberField
open scoped NumberField
open WeierstrassCurve WeierstrassCurve.Affine
open TotallyRealH10 TotallyRealH10.External

/-! ## 1. `c0, c0_ker`: a nonzero multiple of `P` in the kernel of reduction -/

section Reduction

variable {F : Type} [Field F] [NumberField F]

/-- Integral elements of `F` at `w` are approximated by elements of `𝓞 F`. -/
theorem exists_approx (w : Place F) {x : F} (hx : w.valuation F x ≤ 1) :
    ∃ a : 𝓞 F, w.valuation F (x - algebraMap (𝓞 F) F a) < 1 := by
  obtain ⟨a, ha⟩ := w.exists_valuation_sub_lt_of_integer (K := F) hx 1
  refine ⟨a, ?_⟩
  rw [← Valuation.map_neg, neg_sub]
  simpa using ha

/-- Reduction of an element of `F` into the (finite) residue ring `𝓞 F ⧸ w`. -/
noncomputable def res (w : Place F) (x : F) : 𝓞 F ⧸ w.asIdeal :=
  if h : w.valuation F x ≤ 1 then Ideal.Quotient.mk _ (Classical.choose (exists_approx w h))
  else 0

theorem val_sub_lt_one_of_res_eq (w : Place F) {x y : F} (hx : w.valuation F x ≤ 1)
    (hy : w.valuation F y ≤ 1) (h : res w x = res w y) : w.valuation F (x - y) < 1 := by
  simp only [res, hx, hy, dite_true] at h
  set a := Classical.choose (exists_approx w hx)
  set b := Classical.choose (exists_approx w hy)
  have ha : w.valuation F (x - algebraMap (𝓞 F) F a) < 1 := Classical.choose_spec (exists_approx w hx)
  have hb : w.valuation F (y - algebraMap (𝓞 F) F b) < 1 := Classical.choose_spec (exists_approx w hy)
  have hab : a - b ∈ w.asIdeal := Ideal.Quotient.eq.mp h
  have hab' : w.valuation F (algebraMap (𝓞 F) F (a - b)) < 1 :=
    (w.valuation_lt_one_iff_mem _).mpr hab
  have e : x - y = (x - algebraMap (𝓞 F) F a) + algebraMap (𝓞 F) F (a - b) -
      (y - algebraMap (𝓞 F) F b) := by rw [map_sub]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ hb)
  exact (Valuation.map_add _ _ _).trans_lt (max_lt ha hab')

theorem finite_residue (w : Place F) : Finite (𝓞 F ⧸ w.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient w.ne_bot

theorem val_natCast_le_one (w : Place F) (n : ℕ) : w.valuation F (n : F) ≤ 1 := by
  have := w.valuation_le_one (K := F) (n : 𝓞 F)
  simpa using this

theorem curve_eq {B x y : F} (h : (markedCurve B).toAffine.Equation x y) :
    y * (y + B) = x ^ 3 := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simp only [markedCurve] at h
  linear_combination h

/-- `a ≤ 1`, `b < 1` gives `a b < 1`. -/
theorem mul_lt_one_of_le_lt {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b < 1) :
    a * b < 1 :=
  (mul_le_mul' ha le_rfl).trans_lt (by simpa using hb)

/-- `λ d = n`, `v(d) < 1`, `v(n) = 1` give `v(λ) > 1`. -/
theorem one_lt_of_mul_eq (w : Place F) {l d n : F} (h : l * d = n)
    (hd : w.valuation F d < 1) (hn : w.valuation F n = 1) : 1 < w.valuation F l := by
  by_contra hl
  push Not at hl
  have : w.valuation F (l * d) < 1 := by
    rw [map_mul]; exact mul_lt_one_of_le_lt hl hd
  rw [h, hn] at this
  exact lt_irrefl _ this

theorem val_y_le_one (w : Place F) {B x y : F} (hB : w.valuation F B = 1)
    (heq : y * (y + B) = x ^ 3) (hx : w.valuation F x ≤ 1) : w.valuation F y ≤ 1 := by
  by_contra hy
  push Not at hy
  have hyB : w.valuation F (y + B) = w.valuation F y := by
    rw [add_comm]; exact Valuation.map_add_eq_of_lt_right _ (hB.trans_lt hy)
  have h1 : 1 < w.valuation F (y * (y + B)) := by
    rw [map_mul, hyB]; exact one_lt_mul_of_lt_of_le hy hy.le
  rw [heq, map_pow] at h1
  exact absurd h1 (not_lt.mpr (pow_le_one' hx 3))

/-- Smoothness of the reduction of `y² + By = x³` when `v(B) = v(3) = 1`. -/
theorem smooth_red (w : Place F) {B x y : F} (hB : w.valuation F B = 1)
    (h3 : w.valuation F (3 : F) = 1) (heq : y * (y + B) = x ^ 3) (hx : w.valuation F x ≤ 1)
    (hy : w.valuation F y ≤ 1) :
    w.valuation F (3 * x ^ 2) = 1 ∨ w.valuation F (2 * y + B) = 1 := by
  have h2 : w.valuation F (2 : F) ≤ 1 := by exact_mod_cast val_natCast_le_one w 2
  by_contra hc
  push Not at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hx2 : w.valuation F (3 * x ^ 2) ≤ 1 := by
    rw [map_mul, h3, one_mul, map_pow]; exact pow_le_one' hx 2
  have hx2' : w.valuation F x ^ 2 < 1 := by
    have := lt_of_le_of_ne hx2 hc1
    rwa [map_mul, h3, one_mul, map_pow] at this
  have hxl : w.valuation F x < 1 := by
    by_contra hh; push Not at hh
    exact absurd hx2' (not_lt.mpr (one_le_pow₀ hh))
  have hx3 : w.valuation F (y * (y + B)) < 1 := by
    rw [heq, map_pow]
    exact pow_lt_one₀ zero_le hxl (by norm_num)
  rw [map_mul] at hx3
  have hyB : w.valuation F (y + B) ≤ 1 := (Valuation.map_add _ _ _).trans (max_le hy hB.le)
  rcases lt_or_eq_of_le hy with hy1 | hy1
  · -- `v(y) < 1`: `v(2y + B) = v(B) = 1`
    apply hc2
    rw [add_comm, Valuation.map_add_eq_of_lt_left _ ?_, hB]
    rw [hB, map_mul]; exact mul_lt_one_of_le_lt h2 hy1
  · -- `v(y) = 1`, so `v(y + B) < 1`: `2y + B = 2(y + B) - B`
    rw [hy1, one_mul] at hx3
    apply hc2
    have e : 2 * y + B = -B + 2 * (y + B) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ ?_, Valuation.map_neg, hB]
    rw [Valuation.map_neg, hB, map_mul]; exact mul_lt_one_of_le_lt h2 hx3

variable [DecidableEq F]

/-- **Reduction is a homomorphism (the part needed).** Two affine points of `y² + By = x³`
that are integral at a place `w` of good reduction and have the same reduction differ by a
point of the kernel of reduction. -/
theorem inKer_sub_of_congr (w : Place F) {B : F} (hB : w.valuation F B = 1)
    (h3 : w.valuation F (3 : F) = 1) {x1 y1 x2 y2 : F}
    (h1 : (markedCurve B).toAffine.Nonsingular x1 y1)
    (h2 : (markedCurve B).toAffine.Nonsingular x2 y2)
    (hx1 : w.valuation F x1 ≤ 1) (hx2 : w.valuation F x2 ≤ 1)
    (hdx : w.valuation F (x1 - x2) < 1) (hdy : w.valuation F (y1 - y2) < 1) :
    InKernelOfReduction w B (Point.some x1 y1 h1 - Point.some x2 y2 h2) := by
  have e1 := curve_eq h1.1
  have e2 := curve_eq h2.1
  have hy1 := val_y_le_one w hB e1 hx1
  have hnegY : (markedCurve B).toAffine.negY x2 y2 = -y2 - B := by
    simp [WeierstrassCurve.Affine.negY, markedCurve]
  rw [sub_eq_add_neg, Point.neg_some]
  by_cases hxy : x1 = x2 ∧ y1 = (markedCurve B).toAffine.negY x2
      ((markedCurve B).toAffine.negY x2 y2)
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    trivial
  rw [Point.add_some hxy]
  change 1 < w.valuation F ((markedCurve B).toAffine.addX x1 x2
    ((markedCurve B).toAffine.slope x1 x2 y1 ((markedCurve B).toAffine.negY x2 y2)))
  set l := (markedCurve B).toAffine.slope x1 x2 y1 ((markedCurve B).toAffine.negY x2 y2)
    with hl_def
  have hl : 1 < w.valuation F l := by
    have hsm := smooth_red w hB h3 e1 hx1 hy1
    by_cases hx : x1 = x2
    · subst hx
      have hyne : y1 ≠ y2 := by
        intro h; apply hxy; refine ⟨rfl, ?_⟩
        rw [WeierstrassCurve.Affine.negY_negY]; exact h
      have hsum : y1 + y2 + B = 0 := by
        have : (y1 - y2) * (y1 + y2 + B) = 0 := by linear_combination e1 - e2
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (sub_eq_zero.mp h) hyne
        · exact h
      have h2y : 2 * y1 + B = y1 - y2 := by linear_combination hsum
      have hne : y1 ≠ (markedCurve B).toAffine.negY x1 ((markedCurve B).toAffine.negY x1 y2) := by
        rw [WeierstrassCurve.Affine.negY_negY]; exact hyne
      have hsl : l = 3 * x1 ^ 2 / (2 * y1 + B) := by
        rw [hl_def, WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
        simp [WeierstrassCurve.Affine.negY, markedCurve]
        ring_nf
      have hd0 : 2 * y1 + B ≠ 0 := by rw [h2y]; exact sub_ne_zero.mpr hyne
      have h3x : w.valuation F (3 * x1 ^ 2) = 1 := by
        rcases hsm with h | h
        · exact h
        · rw [h2y] at h; rw [h] at hdy; exact absurd hdy (lt_irrefl _)
      refine one_lt_of_mul_eq w (d := 2 * y1 + B) (n := 3 * x1 ^ 2) ?_ (by rw [h2y]; exact hdy)
        h3x
      rw [hsl]; field_simp
    · have hsl : l = (y1 + y2 + B) / (x1 - x2) := by
        rw [hl_def, WeierstrassCurve.Affine.slope_of_X_ne hx, hnegY]; ring
      have hd0 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
      rcases hsm with h | h
      · -- `v(3 x₁²) = 1`: use `λ (y₁ - y₂) = x₁² + x₁ x₂ + x₂²`
        have hs : w.valuation F (x1 ^ 2 + x1 * x2 + x2 ^ 2) = 1 := by
          have e : x1 ^ 2 + x1 * x2 + x2 ^ 2 = 3 * x1 ^ 2 - (x1 - x2) * (2 * x1 + x2) := by ring
          rw [e, Valuation.map_sub_eq_of_lt_left _ ?_, h]
          rw [h, map_mul, mul_comm]
          refine mul_lt_one_of_le_lt ?_ hdx
          refine (Valuation.map_add _ _ _).trans (max_le ?_ hx2)
          rw [map_mul]
          exact (mul_le_mul' (by exact_mod_cast val_natCast_le_one w 2) hx1).trans (by simp)
        refine one_lt_of_mul_eq w (d := y1 - y2) (n := x1 ^ 2 + x1 * x2 + x2 ^ 2) ?_ hdy hs
        rw [hsl]
        field_simp
        linear_combination e1 - e2
      · -- `v(2y₁ + B) = 1`: use `λ (x₁ - x₂) = y₁ + y₂ + B`
        have hs : w.valuation F (y1 + y2 + B) = 1 := by
          have e : y1 + y2 + B = (2 * y1 + B) - (y1 - y2) := by ring
          rw [e, Valuation.map_sub_eq_of_lt_left _ ?_, h]
          rw [h]; exact hdy
        refine one_lt_of_mul_eq w (d := x1 - x2) (n := y1 + y2 + B) ?_ hdx hs
        rw [hsl]; field_simp
  have hadd : (markedCurve B).toAffine.addX x1 x2 l = l ^ 2 - (x1 + x2) := by
    simp [WeierstrassCurve.Affine.addX, markedCurve]; ring
  rw [hadd, Valuation.map_sub_eq_of_lt_left _ ?_, map_pow]
  · exact one_lt_pow₀ hl (by norm_num)
  · rw [map_pow]
    exact ((Valuation.map_add _ _ _).trans (max_le hx1 hx2)).trans_lt (one_lt_pow₀ hl (by norm_num))

/-- The reduction code of a point: `none` on the kernel of reduction, residues otherwise. -/
noncomputable def code (w : Place F) (B : F) :
    (markedCurve B).toAffine.Point → Option ((𝓞 F ⧸ w.asIdeal) × (𝓞 F ⧸ w.asIdeal))
  | .zero => none
  | .some x y _ => if 1 < w.valuation F x then none else some (res w x, res w y)

theorem code_eq (w : Place F) {B : F} (hB : w.valuation F B = 1)
    (h3 : w.valuation F (3 : F) = 1) (Q R : (markedCurve B).toAffine.Point)
    (h : code w B Q = code w B R) :
    InKernelOfReduction w B Q ∨ InKernelOfReduction w B (Q - R) := by
  cases Q with
  | zero => left; trivial
  | some x1 y1 h1 =>
    by_cases hk1 : 1 < w.valuation F x1
    · left; exact hk1
    right
    cases R with
    | zero => simp [code, hk1] at h
    | some x2 y2 h2 =>
      by_cases hk2 : 1 < w.valuation F x2
      · simp [code, hk1, hk2] at h
      simp only [code, hk1, hk2, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      push Not at hk1 hk2
      have hy1 := val_y_le_one w hB (curve_eq h1.1) hk1
      have hy2 := val_y_le_one w hB (curve_eq h2.1) hk2
      exact inKer_sub_of_congr w hB h3 h1 h2 hk1 hk2
        (val_sub_lt_one_of_res_eq w hk1 hk2 h.1) (val_sub_lt_one_of_res_eq w hy1 hy2 h.2)

/-- **Pigeonhole at one place.** At a place of good reduction, some nonzero multiple of any
point lies in the kernel of reduction (finiteness of `E_B(k_w)`). -/
theorem exists_zsmul_inKer (w : Place F) {B : F} (hB : w.valuation F B = 1)
    (h3 : w.valuation F (3 : F) = 1) (P : (markedCurve B).toAffine.Point) :
    ∃ c : ℤ, c ≠ 0 ∧ InKernelOfReduction w B (c • P) := by
  have := finite_residue w
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => code w B (((k : ℤ) + 1) • P))
  rcases code_eq w hB h3 _ _ h with hk | hk
  · exact ⟨(i : ℤ) + 1, by omega, hk⟩
  · refine ⟨(i : ℤ) - j, by omega, ?_⟩
    rwa [← sub_smul, show ((i : ℤ) + 1) - ((j : ℤ) + 1) = (i : ℤ) - j by ring] at hk

/-- **`c0, c0_ker` for a finite set of good places.** Product of the one-place multiples; the
kernel of reduction is stable under `ℤ`-multiples (`X.classical.formalLog`). -/
theorem exists_zsmul_inKer_finset (X : ExternalInputs) {B : F} (SF : Finset (Place F))
    (hgood : ∀ l ∈ SF, l.valuation F B = 1 ∧ l.valuation F (3 : F) = 1)
    (P : (markedCurve B).toAffine.Point) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ l ∈ SF, InKernelOfReduction l B (c • P) := by
  classical
  induction SF using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun l hl => absurd hl (Finset.notMem_empty l)⟩
  | insert l0 s hl0 ih =>
    obtain ⟨c, hc, hker⟩ := ih fun l hl => hgood l (Finset.mem_insert_of_mem hl)
    obtain ⟨hB0, h30⟩ := hgood l0 (Finset.mem_insert_self l0 s)
    obtain ⟨c', hc', hker'⟩ := exists_zsmul_inKer l0 hB0 h30 (c • P)
    refine ⟨c' * c, mul_ne_zero hc' hc, fun l hl => ?_⟩
    rw [mul_smul]
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hker'
    · obtain ⟨hB, h3⟩ := hgood l (Finset.mem_insert_of_mem hl)
      exact (Wave3_FormalLogAndHeight.formalLog_zsmul X B l hB h3 _ (hker l hl) c').1

end Reduction

/-- **Fields `c0`, `c0_ne`, `c0_ker` of `RecognitionInputs`**, for any finite set `SF` of places
of good reduction (in particular for the `SF` of `SF_good`). -/
theorem c0_fields (X : ExternalInputs) {K : TotallyRealField} (E : MarkedCarrier K)
    [NumberField E.F] (SF : Finset (Place E.F))
    (hgood : ∀ l ∈ SF, l.valuation E.F E.B = 1 ∧ l.valuation E.F (3 : E.F) = 1)
    (P : E.points) :
    ∃ c0 : ℤ, c0 ≠ 0 ∧ ∀ l ∈ SF, InKernelOfReduction l E.B (c0 • P) := by
  classical
  exact exists_zsmul_inKer_finset X SF hgood P

/-! ## 2. `p0, S, S_card, S_norm, SF, SF_above, SF_all, SF_good` from Chebotarev -/

section SplitPrime

/-- The finite set of places above a nonzero natural number. -/
theorem exists_placesAbove (F : Type) [Field F] [NumberField F] {p : ℕ} (hp : p ≠ 0) :
    ∃ SF : Finset (Place F), ∀ l : Place F, l ∈ SF ↔ (p : 𝓞 F) ∈ l.asIdeal := by
  have hI : Ideal.span {(p : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp
  refine ⟨(Ideal.finite_factors hI).toFinset, fun l => ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_span_singleton]

/-- A residue field of characteristic `q` has at least `q` elements. -/
theorem le_card_residue {F : Type} [Field F] [NumberField F] (w : Place F) {q : ℕ}
    (hq : q.Prime) (hmem : (q : 𝓞 F) ∈ w.asIdeal) : q ≤ w.asIdeal.absNorm := by
  have := w.isMaximal
  let _ : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  have hfin := finite_residue w
  have hchar : CharP (𝓞 F ⧸ w.asIdeal) q := by
    rw [CharP.charP_iff_prime_eq_zero hq]
    have := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    simpa using this
  have hfact : Fact q.Prime := ⟨hq⟩
  have hinj : Function.Injective (ZMod.castHom (dvd_refl q) (𝓞 F ⧸ w.asIdeal)) :=
    (ZMod.castHom (dvd_refl q) (𝓞 F ⧸ w.asIdeal)).injective
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_zmod] at h
  rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply]

/-- A residue field of characteristic `q` on which `a ↦ a^q` is the identity has `q`
elements. -/
theorem absNorm_eq_of_frob {F : Type} [Field F] [NumberField F] (w : Place F) {q : ℕ}
    (hq : q.Prime) (hmem : (q : 𝓞 F) ∈ w.asIdeal)
    (hfrob : ∀ y : 𝓞 F, y ^ q - y ∈ w.asIdeal) : w.asIdeal.absNorm = q := by
  refine le_antisymm ?_ (le_card_residue w hq hmem)
  have := w.isMaximal
  let _ : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  have hfin := finite_residue w
  let _ := Fintype.ofFinite (𝓞 F ⧸ w.asIdeal)
  classical
  set k := 𝓞 F ⧸ w.asIdeal
  have hroot : ∀ a : k, a ^ q - a = 0 := by
    intro a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_pow, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hfrob y)
  set f : Polynomial k := Polynomial.X ^ q - Polynomial.X
  have hdeg : f.natDegree = q := by
    simp only [f]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq.one_lt]
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    exact hq.ne_zero hdeg.symm
  have hsub : (Finset.univ : Finset k).val ⊆ f.roots := by
    intro a _
    rw [Polynomial.mem_roots hf0, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact hroot a
  have h := Polynomial.card_le_degree_of_subset_roots hsub
  rw [hdeg, Finset.card_univ] at h
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  exact h

/-- **Counting.** If every place above the prime `q` has norm `q` and `q ∉ 𝔮²`, then `q` has
exactly `[K:ℚ]` places above it. -/
theorem card_placesAbove_of_split {K : Type} [Field K] [NumberField K] {q : ℕ} (hq : q.Prime)
    (hnorm : ∀ w : Place K, (q : 𝓞 K) ∈ w.asIdeal → w.asIdeal.absNorm = q)
    (hunr : ∀ w : Place K, (q : 𝓞 K) ∈ w.asIdeal → (q : 𝓞 K) ∉ w.asIdeal ^ 2) :
    ∃ S : Finset (Place K), S.card = Module.finrank ℚ K ∧ (∀ w ∈ S, w.asIdeal.absNorm = q) ∧
      ∀ w : Place K, w ∈ S ↔ (q : 𝓞 K) ∈ w.asIdeal := by
  classical
  obtain ⟨T, hT⟩ := exists_placesAbove K hq.ne_zero
  have hq0 : (q : 𝓞 K) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hprod : Ideal.span {(q : 𝓞 K)} = ∏ w ∈ T, w.asIdeal := by
    have hdvd : ∏ w ∈ T, w.asIdeal ∣ Ideal.span {(q : 𝓞 K)} := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro w _ w' _ hne
        rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
        refine w.isMaximal.coprime_of_ne w'.isMaximal fun h => hne ?_
        exact HeightOneSpectrum.ext h
      · intro w hw
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
        exact (hT w).mp hw
    have hJle : ∀ v ∈ T, ∏ w ∈ T, w.asIdeal ≤ v.asIdeal :=
      fun v hv => Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hv)
    generalize hJ : ∏ w ∈ T, w.asIdeal = J at hdvd hJle ⊢
    obtain ⟨M, hM⟩ := hdvd
    by_cases hMtop : M = ⊤
    · rw [hM, hMtop, Ideal.mul_top]
    exfalso
    obtain ⟨m, hm, hMm⟩ := Ideal.exists_le_maximal M hMtop
    have h1 : (q : 𝓞 K) ∈ J * M := hM ▸ Ideal.mem_span_singleton_self _
    have hqM : (q : 𝓞 K) ∈ M := (Ideal.mul_le_right : J * M ≤ M) h1
    have hmbot : m ≠ ⊥ := by
      intro h
      have := hMm hqM
      rw [h, Ideal.mem_bot] at this
      exact hq0 this
    let v : Place K := ⟨m, hm.isPrime, hmbot⟩
    have hvT : v ∈ T := (hT v).mpr (hMm hqM)
    have hle : J ≤ m := hJle v hvT
    have : (q : 𝓞 K) ∈ v.asIdeal ^ 2 := by
      rw [sq]
      exact Ideal.mul_mono hle hMm h1
    exact hunr v (hMm hqM) this
  have hN1 : Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) = q ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have hN2 : Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) = q ^ T.card := by
    rw [hprod, map_prod, Finset.prod_congr rfl (fun w hw => hnorm w ((hT w).mp hw)),
      Finset.prod_const]
  have hcard : T.card = Module.finrank ℚ K :=
    Nat.pow_right_injective hq.two_le (hN2.symm.trans hN1)
  exact ⟨T, hcard, fun w hw => hnorm w ((hT w).mp hw), hT⟩

/-- A prime ideal containing the rational prime `q` lies over `(q) ⊆ ℤ`. -/
theorem mem_primesOver_span {S : Type*} [CommRing S] {q : ℕ} (hq : q.Prime) (Q : Ideal S)
    [hQ : Q.IsPrime] (hmem : (q : S) ∈ Q) : Q ∈ (Ideal.span {(q : ℤ)}).primesOver S := by
  refine ⟨hQ, ⟨?_⟩⟩
  have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  refine hmax.eq_of_le (Ideal.comap_ne_top _ hQ.ne_top) ?_
  rw [Ideal.span_singleton_le_iff_mem, Ideal.under, Ideal.mem_comap]
  simpa using hmem

section Galois

open IntermediateField

variable (K : Type) [Field K] [NumberField K]

/-- The Galois closure of `K / ℚ`. -/
noncomputable abbrev galClosure : Type := normalClosure ℚ K (AlgebraicClosure K)

instance galClosure.numberField : NumberField (galClosure K) := ⟨⟩

instance algebraicClosure_isAlgebraic : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
  Algebra.IsAlgebraic.trans ℚ K _

instance algebraicClosure_isAlgClosure : IsAlgClosure ℚ (AlgebraicClosure K) :=
  ⟨inferInstance, inferInstance⟩

instance galClosure.isGalois : IsGalois ℚ (galClosure K) := inferInstance

/-- **Trivial Frobenius in the Galois closure ⇒ complete splitting in `K`.** If `p = (q)` is
unramified in the Galois closure `L` of `K` and has trivial Frobenius at some prime of `L`,
then every place of `K` above `q` has norm `q` and `q ∉ 𝔮²`. -/
theorem split_of_trivial_frob {q : ℕ} (hq : q.Prime) (p : Place ℚ)
    (hp : p.asIdeal = Ideal.span {(q : 𝓞 ℚ)}) (hun : UnramifiedIn (galClosure K) p)
    (P : Place (galClosure K)) (hP : LiesOver P p)
    (hfrob : IsFrobeniusAt (1 : galClosure K ≃ₐ[ℚ] galClosure K) p P) :
    (∀ w : Place K, (q : 𝓞 K) ∈ w.asIdeal → w.asIdeal.absNorm = q) ∧
      (∀ w : Place K, (q : 𝓞 K) ∈ w.asIdeal → (q : 𝓞 K) ∉ w.asIdeal ^ 2) := by
  set L := galClosure K
  have hNp : Ideal.absNorm p.asIdeal = q := by
    rw [hp, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
    simp
  have hqp : (q : 𝓞 ℚ) ∈ p.asIdeal := hp ▸ Ideal.mem_span_singleton_self _
  have hqP : (q : 𝓞 L) ∈ P.asIdeal := by
    rw [LiesOver] at hP
    rw [← hP, Ideal.mem_comap] at hqp
    simpa using hqp
  have hfP : ∀ x : 𝓞 L, x ^ q - x ∈ P.asIdeal := by
    intro x
    have h := hfrob x
    rw [hNp] at h
    have e : (1 : L ≃ₐ[ℚ] L) (x : L) - (x : L) ^ q = algebraMap (𝓞 L) L (x - x ^ q) := by
      simp
    rw [e, HeightOneSpectrum.valuation_lt_one_iff_mem] at h
    simpa using P.asIdeal.neg_mem h
  have hall : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (q : 𝓞 L) ∈ Q → ∀ x : 𝓞 L, x ^ q - x ∈ Q := by
    intro Q hQ hqQ x
    obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq ℤ ℚ L (𝓞 L)
      (mem_primesOver_span hq P.asIdeal hqP) (mem_primesOver_span hq Q hqQ)
    rw [← hσ, Ideal.mem_comap, map_sub, map_pow]
    exact hfP _
  have hover : ∀ w : Place K, (q : 𝓞 K) ∈ w.asIdeal → ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧
      Q.comap (algebraMap (𝓞 K) (𝓞 L)) = w.asIdeal ∧ (q : 𝓞 L) ∈ Q := by
    intro w hw
    have := w.isMaximal
    obtain ⟨Q, hQm, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) w.asIdeal
    have hc : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = w.asIdeal := hQ.over.symm
    refine ⟨Q, hQm, hc, ?_⟩
    rw [← hc, Ideal.mem_comap] at hw
    simpa using hw
  refine ⟨fun w hw => ?_, fun w hw hsq => ?_⟩
  · refine absNorm_eq_of_frob w hq hw fun y => ?_
    obtain ⟨Q, hQm, hQc, hqQ⟩ := hover w hw
    have h := hall Q hQm.isPrime hqQ (algebraMap (𝓞 K) (𝓞 L) y)
    rw [← map_pow, ← map_sub] at h
    rw [← hQc, Ideal.mem_comap]
    exact h
  · obtain ⟨Q, hQm, hQc, hqQ⟩ := hover w hw
    have hQbot : Q ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot] at hqQ
      exact hq.ne_zero (by exact_mod_cast hqQ)
    let Qp : Place L := ⟨Q, hQm.isPrime, hQbot⟩
    have hLies : LiesOver Qp p := by
      have hle : p.asIdeal ≤ Q.comap (algebraMap (𝓞 ℚ) (𝓞 L)) := by
        rw [hp, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
        simpa using hqQ
      exact (p.isMaximal.eq_of_le (Ideal.comap_ne_top _ hQm.ne_top) hle).symm
    obtain ⟨x, hx, hval⟩ := hun Qp hLies
    rw [hp, Ideal.mem_span_singleton'] at hx
    obtain ⟨y, rfl⟩ := hx
    have hmap : Ideal.map (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal ≤ Q :=
      Ideal.map_le_iff_le_comap.mpr hQc.ge
    have hq2 : (q : 𝓞 L) ∈ Q ^ 2 := by
      have h := Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 L)) hsq
      rw [Ideal.map_pow, map_natCast, sq] at h
      rw [sq]
      exact Ideal.mul_mono hmap hmap h
    have hx2 : algebraMap (𝓞 ℚ) (𝓞 L) (y * q) ∈ Qp.asIdeal ^ 2 := by
      rw [map_mul, map_natCast]
      exact Ideal.mul_mem_left _ _ hq2
    have h2 := (Qp.intValuation_le_pow_iff_mem _ 2).mpr hx2
    rw [ValEqAt, IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 L) L,
      HeightOneSpectrum.valuation_of_algebraMap] at hval
    rw [hval] at h2
    change WithZero.exp (-1) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) at h2
    rw [WithZero.exp_le_exp] at h2
    omega

open TotallyRealH10.Sec7_NativeIntegerExample (rationalPlacesEquiv rational_place_ideal
  rational_place_norm)

/-- **Completely split primes from Chebotarev** (`X.classical.chebotarev` for the Galois
closure of `K / ℚ` and the trivial class): for every `N` there is a prime `q > N` with exactly
`[K:ℚ]` places of `K` above it, all of norm `q`. -/
theorem exists_split_prime (X : ExternalInputs) (N : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N < q ∧ ∃ S : Finset (Place K), S.card = Module.finrank ℚ K ∧
      (∀ w ∈ S, w.asIdeal.absNorm = q) ∧ ∀ w : Place K, w ∈ S ↔ (q : 𝓞 K) ∈ w.asIdeal := by
  set L := galClosure K
  have hcheb := X.classical.chebotarev ℚ L {1} (by
    intro σ τ hσ
    rw [Set.mem_singleton_iff] at hσ ⊢
    rw [hσ, mul_one, mul_inv_cancel])
  have hδ : (0 : ℝ) < (Nat.card ({1} : Set (L ≃ₐ[ℚ] L)) : ℝ) / (Nat.card (L ≃ₐ[ℚ] L) : ℝ) := by
    apply div_pos
    · simp
    · exact_mod_cast Nat.card_pos
  have hrel := Wave3_CarrierAndFrobenius.relDensity_of_natDensity hδ hcheb
    {n | ∃ p ∈ {p : Place ℚ | UnramifiedIn L p ∧ ∃ P : Place L, LiesOver P p ∧
      ∃ σ ∈ ({1} : Set (L ≃ₐ[ℚ] L)), IsFrobeniusAt σ p P}, Ideal.absNorm p.asIdeal = n}
    (by
      rintro n ⟨p, -, rfl⟩
      rw [← Equiv.apply_symm_apply rationalPlacesEquiv p, rational_place_norm]
      exact (rationalPlacesEquiv.symm p).2)
    (fun p hp => ⟨p, hp, rfl⟩)
  obtain ⟨n, ⟨p, hpS, rfl⟩, hNn⟩ := hrel.infinite.exists_gt N
  set q' := rationalPlacesEquiv.symm p
  have hpq : p = rationalPlacesEquiv q' := (Equiv.apply_symm_apply _ _).symm
  have hp : p.asIdeal = Ideal.span {((q'.val : ℕ) : 𝓞 ℚ)} := by rw [hpq, rational_place_ideal]
  have hNp : Ideal.absNorm p.asIdeal = q'.val := by rw [hpq, rational_place_norm]
  obtain ⟨hun, P, hP, σ, hσ, hfrob⟩ := hpS
  rw [Set.mem_singleton_iff] at hσ
  subst hσ
  obtain ⟨h1, h2⟩ := split_of_trivial_frob K q'.2 p hp hun P hP hfrob
  obtain ⟨S, hS, hSn, hSa⟩ := card_placesAbove_of_split q'.2 h1 h2
  exact ⟨q'.val, q'.2, hNp ▸ hNn, S, hS, hSn, hSa⟩

end Galois

/-- Away from finitely many primes, every place of `F` above `q` has `v(B) = v(3) = 1`. -/
theorem exists_good_bound {F : Type} [Field F] [NumberField F] (B : F) (hB : B ≠ 0) :
    ∃ N0 : ℕ, ∀ q : ℕ, q.Prime → N0 < q → ∀ l : Place F, (q : 𝓞 F) ∈ l.asIdeal →
      l.valuation F B = 1 ∧ l.valuation F (3 : F) = 1 := by
  obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) B
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hB
  have had : a * d ≠ 0 := mul_ne_zero ha0 hd0
  refine ⟨max 3 (Ideal.absNorm (Ideal.span {a * d})), fun q hq hqN l hl => ?_⟩
  have hnot : ∀ z : 𝓞 F, z ∣ a * d → z ∉ l.asIdeal := by
    intro z hz hzl
    have hadl : a * d ∈ l.asIdeal := Ideal.mem_of_dvd _ hz hzl
    have h1 : Ideal.absNorm l.asIdeal ∣ Ideal.absNorm (Ideal.span {a * d}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hadl)
    have h0 : Ideal.absNorm (Ideal.span {a * d}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
      exact had
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h1
    have h3 := le_card_residue l hq hl
    omega
  have hv : ∀ z : 𝓞 F, z ∉ l.asIdeal → l.valuation F (algebraMap (𝓞 F) F z) = 1 := by
    intro z hz
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hz
  refine ⟨?_, ?_⟩
  · rw [map_div₀, hv a (hnot a (dvd_mul_right a d)), hv d (hnot d (dvd_mul_left d a)), div_one]
  · have h3 : (3 : 𝓞 F) ∉ l.asIdeal := by
      intro h3
      have hcop : Nat.Coprime q 3 := (Nat.coprime_primes hq Nat.prime_three).mpr (by omega)
      have hic : IsCoprime ((q : ℤ) : 𝓞 F) ((3 : ℤ) : 𝓞 F) :=
        (Nat.isCoprime_iff_coprime.mpr hcop).map (Int.castRingHom (𝓞 F))
      obtain ⟨u, v, huv⟩ := hic
      apply l.isPrime.ne_top
      rw [Ideal.eq_top_iff_one, ← huv]
      push_cast
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hl) (Ideal.mul_mem_left _ _ h3)
    have := hv 3 h3
    rwa [map_ofNat] at this

/-- **Fields `p0, two_le_p0, S, S_card, S_norm, SF, SF_above, SF_good, SF_all` of
`RecognitionInputs`**, from `X.classical.chebotarev` (with `p₀` prime and as large as wanted). -/
theorem p0_fields (X : ExternalInputs) {K : TotallyRealField} [NumberField K.carrier]
    (E : MarkedCarrier K) [NumberField E.F] (N : ℕ) :
    ∃ p0 : ℕ, p0.Prime ∧ N < p0 ∧ 2 ≤ p0 ∧
      (∃ S : Finset (Place K.carrier), S.card = Module.finrank ℚ K.carrier ∧
        ∀ w ∈ S, w.asIdeal.absNorm = p0) ∧
      ∃ SF : Finset (Place E.F), (∀ l ∈ SF, (p0 : 𝓞 E.F) ∈ l.asIdeal) ∧
        (∀ l ∈ SF, l.valuation E.F E.B = 1 ∧ l.valuation E.F (3 : E.F) = 1) ∧
        (∀ l : Place E.F, (p0 : 𝓞 E.F) ∈ l.asIdeal → l ∈ SF) := by
  obtain ⟨N0, hN0⟩ := exists_good_bound E.B E.B_ne_zero
  obtain ⟨q, hq, hqN, S, hS, hSn, -⟩ := exists_split_prime K.carrier X (max N N0)
  obtain ⟨SF, hSF⟩ := exists_placesAbove E.F hq.ne_zero
  refine ⟨q, hq, lt_of_le_of_lt (le_max_left _ _) hqN, hq.two_le, ⟨S, hS, hSn⟩, SF,
    fun l hl => (hSF l).mp hl, fun l hl => ?_, fun l hl => (hSF l).mpr hl⟩
  exact hN0 q hq (lt_of_le_of_lt (le_max_right _ _) hqN) l ((hSF l).mp hl)

end SplitPrime

end TotallyRealH10.Wave6_RecognitionDischarge

#print axioms TotallyRealH10.Wave6_RecognitionDischarge.exists_approx
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.val_sub_lt_one_of_res_eq
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.smooth_red
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.inKer_sub_of_congr
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.code_eq
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.exists_zsmul_inKer
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.exists_zsmul_inKer_finset
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.c0_fields
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.exists_placesAbove
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.le_card_residue
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.absNorm_eq_of_frob
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.card_placesAbove_of_split
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.mem_primesOver_span
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.split_of_trivial_frob
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.exists_split_prime
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.exists_good_bound
#print axioms TotallyRealH10.Wave6_RecognitionDischarge.p0_fields
