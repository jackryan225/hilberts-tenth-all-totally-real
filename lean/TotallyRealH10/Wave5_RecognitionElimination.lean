import TotallyRealH10.Wave4_FinalAssembly

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Wave 5 (3A): `ResidualClassicalGlue.recognition` from primitive inputs

`Wave4_FinalAssembly.ResidualClassicalGlue.recognition` asks for a whole
`Wave3_SquaringAndRecognition.RecognitionPremise`: a `K`-Diophantine local predicate, its
soundness (a numerator-norm certificate) and its completeness at every integer. This file
*constructs* that premise (`recognitionPremise_of_inputs`) from `External.ExternalInputs` and
the structure `RecognitionInputs`, whose fields are the individual cited inputs of §7.1–§7.2.

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`):
* the concrete local predicate `Loc` (items (2) and (3) of `Nat_K`) and index relation `NatRel`
  (item (1)) on `(P', W, W') = ([a]P, [c]P, [nc]P)`;
* `loc_dioph`: `Loc` is Diophantine over `K` in `x` and the `pointCodingK` coordinates (the
  one-input test from its presentation; `α_W ∈ 𝒪_{F,S_F}` from Daans's Lemma 5.2 over `F`,
  `X.published.daans_5_2`, restricted to `K` with `dio_restrict`);
* `loc_sound`: every solution yields `NumeratorNormCertificate x n` (formal group
  `X.classical.formalLog` via `formal_mul_soundness`, valuation descent `F → K` from Mathlib's
  `valuation_liesOver`, the §7.1 test soundness), so `eq_of_numeratorNormCertificate` gives
  `x = n`;
* `loc_complete`: every `n ∈ ℤ` has witnesses (formal-group depth growth under `[p₀]` proved
  from `X.classical.formalLog`, `formal_mul_completeness`, common shift);
* `ResidualClassicalGlueW5`, the glue with `recognition` replaced by `recognitionInputs`, its
  conversion `toGlue`, and Theorem 1.1 from it (`theorem_1_1_W5`, `theorem_1_1_full_W5`).
-/

namespace TotallyRealH10.Wave5_RecognitionElimination

open IsDedekindDomain NumberField
open scoped NumberField
open TotallyRealH10 TotallyRealH10.External TotallyRealH10.FieldCoordinateEquations
open TotallyRealH10.Sec6_EllipticDiophantine
open TotallyRealH10.Sec7_NumberFieldRecognition (ord valuation_eq_of_ne_zero)

/-! ## 1. Formal parameter, kernel of reduction and `p₀`-adic depth -/

section Formal

variable {F : Type} [Field F] [NumberField F]

/-- In `ℤᵐ⁰`, an element `< 1` is `≤ exp (-1)`. -/
theorem le_exp_neg_one_of_lt_one {a : WithZero (Multiplicative ℤ)} (h : a < 1) :
    a ≤ WithZero.exp (-1) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_le
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, a = WithZero.exp k := ⟨WithZero.log a, (WithZero.exp_log ha).symm⟩
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    exact WithZero.exp_le_exp.mpr (by omega)

/-- A point of the kernel of reduction at a place of good reduction has formal parameter of
positive valuation. -/
theorem valuation_formalParam_lt_one (B : F) (w : Place F) (hB : w.valuation F B = 1)
    (W : (markedCurve B).toAffine.Point) (hW : InKernelOfReduction w B W) :
    w.valuation F (formalParam B W) < 1 := by
  cases W with
  | zero => simp [formalParam]
  | some x y h =>
    change 1 < w.valuation F x at hW
    have heq : y * (y + B) = x ^ 3 := by
      have := h.1
      change (Sec2_MarkedCurvePoints.model B).toAffine.Equation x y at this
      exact (Sec2_MarkedCurvePoints.model_equation B x y).mp this
    have hx3 : 1 < w.valuation F x ^ 3 := one_lt_pow₀ hW (by norm_num)
    -- `v(y) > 1`
    have hy : 1 < w.valuation F y := by
      by_contra hle
      push Not at hle
      have h1 : w.valuation F (y + B) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le hle hB.le)
      have : w.valuation F (y * (y + B)) ≤ 1 := by
        rw [map_mul]
        exact mul_le_one' hle h1
      rw [heq, map_pow] at this
      exact absurd this (not_le.mpr hx3)
    have hyB : w.valuation F (y + B) = w.valuation F y := by
      rw [add_comm]
      exact Valuation.map_add_eq_of_lt_right _ (hB.trans_lt hy)
    have hyy : w.valuation F y ^ 2 = w.valuation F x ^ 3 := by
      rw [sq, ← map_pow, ← heq, map_mul, hyB]
    have hy0 : w.valuation F y ≠ 0 := ne_of_gt (lt_trans zero_lt_one hy)
    change w.valuation F (-x / y) < 1
    rw [map_div₀, Valuation.map_neg]
    rw [div_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm hy0))]
    by_contra hle
    push Not at hle
    have h2 : w.valuation F y ^ 2 ≤ w.valuation F x ^ 2 := pow_le_pow_left₀ zero_le hle 2
    have h3 : w.valuation F x ^ 2 < w.valuation F x ^ 3 := by
      rw [pow_succ _ 2]
      exact lt_mul_of_one_lt_right (pow_pos (lt_trans zero_lt_one hW) 2) hW
    rw [hyy] at h2
    exact absurd h2 (not_le.mpr h3)

variable [DecidableEq F]

/-- **Depth growth under `[p₀]`.** At a good place above `p₀`, multiplication by `p₀` on the
kernel of reduction lowers the valuation of the formal parameter by at least one step. -/
theorem valuation_formalParam_nsmul_p0 (X : ExternalInputs) (B : F) (w : Place F)
    (hB : w.valuation F B = 1) (h3 : w.valuation F (3 : F) = 1) (p0 : ℕ)
    (hp0 : (p0 : 𝓞 F) ∈ w.asIdeal)
    (V : (markedCurve B).toAffine.Point) (hV : InKernelOfReduction w B V) :
    w.valuation F (formalParam B (p0 • V)) ≤
      w.valuation F (formalParam B V) * WithZero.exp (-1) := by
  have hA := (X.classical.formalLog F B w hB h3).2.2.2 (p0 : ℤ) V hV
  rw [natCast_zsmul] at hA
  set t := formalParam B V
  have hvt : w.valuation F t ≤ WithZero.exp (-1) :=
    le_exp_neg_one_of_lt_one (valuation_formalParam_lt_one B w hB V hV)
  have hvp : w.valuation F (p0 : F) ≤ WithZero.exp (-1) := by
    apply le_exp_neg_one_of_lt_one
    have : w.valuation F (algebraMap (𝓞 F) F (p0 : 𝓞 F)) < 1 :=
      (w.valuation_lt_one_iff_mem _).mpr hp0
    simpa using this
  have hsplit : formalParam B (p0 • V) =
      (formalParam B (p0 • V) - ((p0 : ℤ) : F) * t) + ((p0 : ℤ) : F) * t := by ring
  rw [hsplit]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · refine hA.trans ?_
    rw [sq]
    exact mul_le_mul' le_rfl hvt
  · rw [map_mul, mul_comm]
    push_cast
    exact mul_le_mul' le_rfl hvp

/-- Iterating: `v(t([p₀^j] V)) ≤ v(t(V)) · exp(-j)`, and `[p₀^j] V` stays in the kernel. -/
theorem depth_pow_p0 (X : ExternalInputs) (B : F) (w : Place F)
    (hB : w.valuation F B = 1) (h3 : w.valuation F (3 : F) = 1) (p0 : ℕ)
    (hp0 : (p0 : 𝓞 F) ∈ w.asIdeal)
    (V : (markedCurve B).toAffine.Point) (hV : InKernelOfReduction w B V) (j : ℕ) :
    InKernelOfReduction w B ((p0 ^ j) • V) ∧
      w.valuation F (formalParam B ((p0 ^ j) • V)) ≤
        w.valuation F (formalParam B V) * WithZero.exp (-(j : ℤ)) := by
  induction j with
  | zero => simpa using hV
  | succ j ih =>
    have hker : InKernelOfReduction w B ((p0 ^ (j + 1)) • V) := by
      have := (Wave3_FormalLogAndHeight.formalLog_zsmul X B w hB h3 _ ih.1 (p0 : ℤ)).1
      rwa [natCast_zsmul, ← mul_nsmul', ← pow_succ'] at this
    refine ⟨hker, ?_⟩
    have hstep := valuation_formalParam_nsmul_p0 X B w hB h3 p0 hp0 _ ih.1
    rw [← mul_nsmul', ← pow_succ'] at hstep
    refine hstep.trans ?_
    calc w.valuation F (formalParam B ((p0 ^ j) • V)) * WithZero.exp (-1)
        ≤ w.valuation F (formalParam B V) * WithZero.exp (-(j : ℤ)) * WithZero.exp (-1) :=
          mul_le_mul' ih.2 le_rfl
      _ = w.valuation F (formalParam B V) * WithZero.exp (-((j + 1 : ℕ) : ℤ)) := by
          rw [mul_assoc, ← WithZero.exp_add]
          congr 2
          push_cast
          ring

/-- **Depth at `p₀`.** For `V ≠ O` in the kernel of reduction at a good place above `p₀` with
`[p₀^j] V ≠ O`, the formal parameter of `[p₀^j] V` has order `≥ j + 1`. -/
theorem ord_formalParam_pow_p0 (X : ExternalInputs) (B : F) (w : Place F)
    (hB : w.valuation F B = 1) (h3 : w.valuation F (3 : F) = 1) (p0 : ℕ)
    (hp0 : (p0 : 𝓞 F) ∈ w.asIdeal)
    (V : (markedCurve B).toAffine.Point) (hV : InKernelOfReduction w B V) (j : ℕ)
    (hne : (p0 ^ j) • V ≠ 0) :
    InKernelOfReduction w B ((p0 ^ j) • V) ∧
      ((j : ℤ) + 1) ≤ ord w (formalParam B ((p0 ^ j) • V)) := by
  obtain ⟨hker, hval⟩ := depth_pow_p0 X B w hB h3 p0 hp0 V hV j
  refine ⟨hker, ?_⟩
  have ht0 := Wave3_FormalLogAndHeight.formalParam_ne_zero B w _ hker hne
  have hvt : w.valuation F (formalParam B V) ≤ WithZero.exp (-1) :=
    le_exp_neg_one_of_lt_one (valuation_formalParam_lt_one B w hB V hV)
  have h := hval.trans (mul_le_mul' hvt le_rfl)
  rw [valuation_eq_of_ne_zero w ht0, ← WithZero.exp_add, WithZero.exp_le_exp] at h
  omega

end Formal

/-! ## 2. The concrete data of `Nat_K` on the marked carrier -/

section Carrier

open TotallyRealH10.Wave3_SquaringAndRecognition
open TotallyRealH10.Sec7_NumeratorIdealNorm (numeratorIdealNorm)

variable {K : TotallyRealField} [NumberField K.carrier] (E : MarkedCarrier K) [NumberField E.F]
  {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb K.carrier E.F)

/-- The formal parameter `t_E = -x/y` on `E_B(F)` (`t_E(O) = 0`). -/
noncomputable def tE (W : E.points) : E.F := formalParam E.B W

/-- The `x`-coordinate (`0` at `O`). -/
def xE : E.points → E.F
  | .zero => 0
  | .some x _ _ => x

/-- `ρ_E(P) = 1 / x(P)`. -/
noncomputable def rhoE (W : E.points) : E.F := (xE E W)⁻¹

/-- The semilocal auxiliary element `α_W = (t_E(W') - x t_E(W)) / t_E(W)²` of §7.2(3). -/
noncomputable def alphaW (x : E.F) (W W' : E.points) : E.F :=
  (tE E W' - x * tE E W) / tE E W ^ 2

/-- **The index relation of §7.2(1)** on `(a, c, k, n, H, d₁) ∈ ℤ⁶`, for `P' = [a]P`,
`W = [c]P`, `W' = [k]P`:
`a ≠ 0`, `c ≠ 0`, `k = n c` (so `W' = [n]W`), `d₁ ≥ d₁,min`, `H = A(P')^{d₁}`,
`max(1, |n|) ≤ 2^H`, and at every `F`-place `𝔩` of the fibre `S_F` above `p₀`, `W` lies in the
kernel of reduction with `v_𝔩(t_E(W)) ≥ D H`. -/
def NatRel (P : E.points) (SF : Finset (Place E.F)) (D d1min : ℕ) : Set (Fin 6 → ℤ) :=
  {m | m 0 ≠ 0 ∧ m 1 ≠ 0 ∧ m 2 = m 3 * m 1 ∧ (d1min : ℤ) ≤ m 5 ∧
    m 4 = ((numeratorIdealNorm (rhoE E (m 0 • P)) ^ (m 5).toNat : ℕ) : ℤ) ∧
    max 1 (m 3).natAbs ≤ 2 ^ (m 4).toNat ∧
    ∀ 𝔩 ∈ SF, InKernelOfReduction 𝔩 E.B (m 1 • P) ∧ (D : ℤ) * m 4 ≤ ord 𝔩 (tE E (m 1 • P))}

/-- **The primitive inputs of Theorem 7.1** for the CM basis point `P`. Each field is a single
cited statement of the manuscript (or a classical fact absent from Mathlib); everything else
in `RecognitionPremise` is derived below.

* `p0, S`: the completely split prime `p₀` of §4.3 and its `[K:ℚ]` degree-one places
  (Chebotarev);
* `SF`: the (finite) set of all places of `F` above `p₀` (`SF_above`, `SF_all`), at which
  `E_B` has good reduction (`SF_good`);
* `qa, qb, q_ram`: a quaternion algebra `[qa, qb)_F` ramified exactly at `S_F`
  (Albert–Brauer–Hasse–Noether), whence Daans makes `𝒪_{F, S_F}` Diophantine;
* `Test`, `test_dioph`, `test_sound`, `test_complete`: the one-group one-input test of §5
  (`Test(ξ; (ρ_E(P')))`) with its `K`-Diophantine presentation, its §7.1 numerator-ideal
  soundness and its Proposition 5.4 common-shift completeness on a finite-index subgroup;
* `c0, c0_ker`: a nonzero multiple of `P` in the kernel of reduction at every place of `S_F`
  (finiteness of `E_B(k_𝔩)`);
* `rel_re`: the index relation `NatRel` is recursively enumerable ("exact arithmetic decides
  this relation", §7.2(1)). -/
structure RecognitionInputs (P : E.points) : Type where
  p0 : ℕ
  two_le_p0 : 2 ≤ p0
  S : Finset (Place K.carrier)
  S_card : S.card = Module.finrank ℚ K.carrier
  S_norm : ∀ w ∈ S, w.asIdeal.absNorm = p0
  SF : Finset (Place E.F)
  SF_above : ∀ 𝔩 ∈ SF, (p0 : 𝓞 E.F) ∈ 𝔩.asIdeal
  SF_good : ∀ 𝔩 ∈ SF, 𝔩.valuation E.F E.B = 1 ∧ 𝔩.valuation E.F (3 : E.F) = 1
  SF_all : ∀ 𝔩 : Place E.F, (p0 : 𝓞 E.F) ∈ 𝔩.asIdeal → 𝔩 ∈ SF
  qa : E.F
  qb : E.F
  q_ne : (1 + 4 * qa) * qb ≠ 0
  q_nonreal : DaansNonreal qa qb
  q_ram : ∀ 𝔩 : Place E.F, DaansRamified qa qb 𝔩 ↔ 𝔩 ∈ SF
  Test : K.carrier → E.points → Prop
  test_dioph : IsDiophantineOn (fun u : Unit ⊕ (Fin 3 × ιb) → K.carrier =>
    ∃ A : E.points, (∀ r, (pointCodingK E b).e A r = u (Sum.inr r)) ∧ Test (u (Sum.inl ())) A)
  CH : ℝ
  κ : ℝ
  CH_nonneg : 0 ≤ CH
  κ_nonneg : 0 ≤ κ
  test_sound : ∀ (ξ : K.carrier) (P' : E.points), P' ≠ 0 → Test ξ P' →
    ∃ (T : Finset (Place K.carrier)) (L : Finset ℕ), (∀ p ∈ L, p.Prime) ∧
      (∀ w ∈ T, ∃ p ∈ L, (p : 𝓞 K.carrier) ∈ w.asIdeal) ∧
      (∀ p ∈ L, ∃ v : Place E.F, (p : 𝓞 E.F) ∈ v.asIdeal ∧ 0 < ord v (rhoE E P')) ∧
      genuineWeilHeight K.carrier ξ ≤ CH * ((∏ w ∈ T, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ
  test_complete : ∀ n : ℤ, ∃ (ξ0 : K.carrier) (M : ℤ), M ≠ 0 ∧
    ∀ a : ℤ, M ∣ a → a ≠ 0 → Test ξ0 (a • P) ∧ Test (ξ0 + (n : K.carrier)) (a • P)
  c0 : ℤ
  c0_ne : c0 ≠ 0
  c0_ker : ∀ 𝔩 ∈ SF, InKernelOfReduction 𝔩 E.B (c0 • P)
  rel_re : ∀ D d1min : ℕ, IntREPred (NatRel E P SF D d1min)

variable {E b}

/-- The fields `SF`, `SF_above`, `SF_all` of `RecognitionInputs` only *name* the finite set
of places above `p₀`: it exists for every `p ≠ 0`. -/
theorem exists_placesAbove (F : Type) [Field F] [NumberField F] {p : ℕ} (hp : p ≠ 0) :
    ∃ SF : Finset (Place F), ∀ 𝔩 : Place F, 𝔩 ∈ SF ↔ (p : 𝓞 F) ∈ 𝔩.asIdeal := by
  have hI : Ideal.span {(p : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp
  refine ⟨(Ideal.finite_factors hI).toFinset, fun 𝔩 => ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_span_singleton]

/-- Every place of `K` has a place of `F` above it, and orders multiply by the ramification
index (Mathlib's `valuation_liesOver`). -/
theorem exists_place_above {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (w : Place K) :
    ∃ 𝔩 : Place F, 0 < w.asIdeal.ramificationIdx' 𝔩.asIdeal ∧
      (∀ a : 𝓞 K, a ∈ w.asIdeal → algebraMap (𝓞 K) (𝓞 F) a ∈ 𝔩.asIdeal) ∧
      ∀ y : K, y ≠ 0 →
        ord 𝔩 (algebraMap K F y) = (w.asIdeal.ramificationIdx' 𝔩.asIdeal : ℤ) * ord w y := by
  have hmax : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨Q, hQmax, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) w.asIdeal
  have hQbot : Q ≠ ⊥ := by
    intro h
    subst h
    have := hQ.over
    apply w.ne_bot
    rw [this]
    simp [Ideal.under_bot]
  let 𝔩 : Place F := ⟨Q, hQmax.isPrime, hQbot⟩
  have hl : 𝔩.asIdeal.LiesOver w.asIdeal := hQ
  refine ⟨𝔩, Nat.pos_of_ne_zero
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver 𝔩.asIdeal w.ne_bot), ?_, ?_⟩
  · intro a ha
    rw [hQ.over] at ha
    exact ha
  · intro y hy
    have h := HeightOneSpectrum.valuation_liesOver F w 𝔩 y
    have hy' : algebraMap K F y ≠ 0 := by simpa using hy
    rw [valuation_eq_of_ne_zero w hy, valuation_eq_of_ne_zero 𝔩 hy', ← WithZero.exp_nsmul,
      WithZero.exp_inj] at h
    simp only [nsmul_eq_mul] at h
    linarith

noncomputable def ramIdx {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (q : Place K × Place F) : ℕ :=
  q.1.asIdeal.ramificationIdx' q.2.asIdeal

theorem ramIdx_apply {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (w : Place K) (l : Place F) :
    ramIdx (w, l) = w.asIdeal.ramificationIdx' l.asIdeal := rfl

/-- The maximal ramification index of the places of `S_F` over the places of `S`. -/
noncomputable def RecognitionInputs.eF {P : E.points} (I : RecognitionInputs E b P) : ℕ :=
  (I.S ×ˢ I.SF).sup ramIdx

/-- Every split place `w ∈ S` is covered by a place `𝔩 ∈ S_F`, with descent of orders. -/
theorem RecognitionInputs.cover {P : E.points} (I : RecognitionInputs E b P) :
    ∀ w ∈ I.S, ∃ 𝔩 ∈ I.SF, ∃ e : ℕ, 0 < e ∧ e ≤ I.eF ∧
      ∀ y : K.carrier, y ≠ 0 → ord 𝔩 (algebraMap K.carrier E.F y) = e * ord w y := by
  intro w hw
  obtain ⟨𝔩, he, hmem, hdesc⟩ := exists_place_above (F := E.F) w
  have hp0w : (I.p0 : 𝓞 K.carrier) ∈ w.asIdeal := by
    have := Ideal.absNorm_mem w.asIdeal
    rw [I.S_norm w hw] at this
    exact this
  have hp0l : (I.p0 : 𝓞 E.F) ∈ 𝔩.asIdeal := by
    have h := hmem _ hp0w
    rw [map_natCast] at h
    exact h
  have h𝔩 : 𝔩 ∈ I.SF := I.SF_all 𝔩 hp0l
  have hle : ramIdx (w, 𝔩) ≤ I.eF := Finset.le_sup (Finset.mem_product.mpr ⟨hw, h𝔩⟩)
  rw [ramIdx_apply] at hle
  exact ⟨𝔩, h𝔩, _, he, hle, hdesc⟩

/-- The local part of `Nat_K(x)` on `A = (P', W, W', ·, ·, ·)`: items (2) and (3) of §7.2. -/
def Loc {P : E.points} (I : RecognitionInputs E b P) (x : K.carrier) (A : Fin 6 → E.points) :
    Prop :=
  (∃ ξ0 : K.carrier, I.Test ξ0 (A 0) ∧ I.Test (ξ0 + x) (A 0)) ∧
    DaansT I.qa I.qb I.qa I.qb (alphaW E (algebraMap K.carrier E.F x) (A 1) (A 2))

theorem zsmul_ne_zero_of_cmBasis {P Q : E.points} (hB : CMBasis E P Q) {a : ℤ} (ha : a ≠ 0) :
    a • P ≠ 0 := by
  intro h
  have := @hB.2.1 (a, 0) (0, 0) (by simpa using h)
  exact ha (congrArg Prod.fst this)

/-- A nonzero point of the kernel of reduction at `𝔩` has `A(ρ_E) ≥ N(𝔩) ≥ 2`. -/
theorem two_le_numeratorIdealNorm (𝔩 : Place E.F) (W : E.points) (hW0 : W ≠ 0)
    (hW : InKernelOfReduction 𝔩 E.B W) : 2 ≤ numeratorIdealNorm (rhoE E W) := by
  cases W with
  | zero => exact absurd rfl hW0
  | some x y h =>
    change 1 < 𝔩.valuation E.F x at hW
    have hx : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hW
      exact absurd hW (not_lt.mpr zero_le)
    have hρ : rhoE E (.some x y h) = x⁻¹ := rfl
    have hpos : 0 < ord 𝔩 x⁻¹ := by
      have hv : 𝔩.valuation E.F x⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hW
      rw [valuation_eq_of_ne_zero 𝔩 (inv_ne_zero hx), ← WithZero.exp_zero,
        WithZero.exp_lt_exp] at hv
      omega
    obtain ⟨-, -, -, hdvd, hlt⟩ :=
      Sec7_NumeratorIdealNorm.numeratorExponent_pos_despite_denominator hpos
    rw [hρ]
    have h1 := Sec7_NumeratorIdealNorm.one_le_numeratorIdealNorm x⁻¹
    exact (Nat.le_of_dvd (by omega) hdvd).trans' hlt

/-! ## 3. Soundness: a numerator-norm certificate -/

theorem loc_sound (X : ExternalInputs) {P Q : E.points} (hB : CMBasis E P Q)
    (I : RecognitionInputs E b P) (t0 : ℕ)
    (ht0 : (2 * I.CH + Real.log 2) + 2 * Real.log 2 < (t0 : ℝ) * Real.log (I.p0 : ℝ))
    (d1min : ℕ) (hd1 : (Module.finrank ℚ K.carrier : ℝ) * I.κ ≤ d1min)
    (x : K.carrier) (A : Fin 6 → E.points) (m : Fin 6 → ℤ) (hL : Loc I x A)
    (hA : ∀ j, A j = m j • P) (hm : m ∈ NatRel E P I.SF (I.eF * t0) d1min) :
    NumeratorNormCertificate x (m 3) := by
  classical
  obtain ⟨⟨ξ0, hT0, hT1⟩, hD⟩ := hL
  obtain ⟨hm0, hm1, hm2, hd, hm4, hsize, hSF⟩ := hm
  have hP' : A 0 ≠ 0 := by rw [hA 0]; exact zsmul_ne_zero_of_cmBasis hB hm0
  obtain ⟨T0, L0, hL0p, hT0L, hL0c, hh0⟩ := I.test_sound ξ0 (A 0) hP' hT0
  obtain ⟨T1, L1, hL1p, hT1L, hL1c, hh1⟩ := I.test_sound (ξ0 + x) (A 0) hP' hT1
  have hH : (m 4).toNat = numeratorIdealNorm (rhoE E (A 0)) ^ (m 5).toNat := by
    rw [hm4, Int.toNat_natCast, hA 0]
  refine ⟨E.F, inferInstance, inferInstance, rhoE E (A 0), ξ0, T0, T1, L0 ∪ L1, (m 5).toNat,
    I.κ, I.CH, I.S, I.p0, t0, ?_, ?_, ?_, ?_, I.κ_nonneg, I.CH_nonneg, ?_, hh0, hh1, I.S_card,
    I.S_norm, by have := I.two_le_p0; omega, ht0, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    exacts [hL0p p hp, hL1p p hp]
  · intro w hw
    obtain ⟨p, hp, hpw⟩ := hT0L w hw
    exact ⟨p, Finset.mem_union_left _ hp, hpw⟩
  · intro w hw
    obtain ⟨p, hp, hpw⟩ := hT1L w hw
    exact ⟨p, Finset.mem_union_right _ hp, hpw⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    exacts [hL0c p hp, hL1c p hp]
  · refine hd1.trans ?_
    have : d1min ≤ (m 5).toNat := by omega
    exact_mod_cast this
  · rw [← hH]
    exact hsize
  · intro hxn w hw
    obtain ⟨𝔩, h𝔩, e, he0, heF, hdesc⟩ := I.cover w hw
    obtain ⟨hker, hdepth⟩ := hSF 𝔩 h𝔩
    obtain ⟨hgB, hg3⟩ := I.SF_good 𝔩 h𝔩
    have hW0 : m 1 • P ≠ 0 := zsmul_ne_zero_of_cmBasis hB hm1
    have hint := hD 𝔩 ((I.q_ram 𝔩).mpr h𝔩) ((I.q_ram 𝔩).mpr h𝔩)
    rw [hA 1, hA 2, hm2, mul_smul] at hint
    have hxF : algebraMap K.carrier E.F x ≠ ((m 3 : ℤ) : E.F) := by
      intro h
      apply hxn
      apply (algebraMap K.carrier E.F).injective
      rw [h, map_intCast]
    have hsound := Wave3_FormalLogAndHeight.formal_mul_soundness X E.B 𝔩 hgB hg3 (m 1 • P)
      hker hW0 (m 3) (algebraMap K.carrier E.F x) hint hxF
    have hsub : algebraMap K.carrier E.F x - ((m 3 : ℤ) : E.F) =
        algebraMap K.carrier E.F (x - (m 3 : K.carrier)) := by
      rw [map_sub, map_intCast]
    rw [hsub, hdesc _ (sub_ne_zero.mpr hxn)] at hsound
    have hH' : m 4 = ((numeratorIdealNorm (rhoE E (A 0)) ^ (m 5).toNat : ℕ) : ℤ) := by
      rw [hm4, hA 0]
    rw [hH'] at hdepth
    set H : ℕ := numeratorIdealNorm (rhoE E (A 0)) ^ (m 5).toNat
    set o := ord w (x - (m 3 : K.carrier))
    have h1 : ((I.eF * t0 : ℕ) : ℤ) * (H : ℤ) ≤ (e : ℤ) * o := hdepth.trans hsound
    have h2 : (e : ℤ) * ((t0 * H : ℕ) : ℤ) ≤ (e : ℤ) * o := by
      refine le_trans ?_ h1
      push_cast
      have : (e : ℤ) ≤ I.eF := by exact_mod_cast heF
      have ht : (0 : ℤ) ≤ (t0 : ℤ) * H := by positivity
      nlinarith
    exact le_of_mul_le_mul_left h2 (by exact_mod_cast he0)

/-! ## 4. Completeness at every integer -/

theorem loc_complete (X : ExternalInputs) {P Q : E.points} (hB : CMBasis E P Q)
    (I : RecognitionInputs E b P) (D d1min : ℕ) (n : ℤ) :
    ∃ (A : Fin 6 → E.points) (m : Fin 6 → ℤ), Loc I (n : K.carrier) A ∧
      (∀ j, A j = m j • P) ∧ m ∈ NatRel E P I.SF D d1min := by
  classical
  obtain ⟨ξ0, M, hM, hTest⟩ := I.test_complete n
  -- a place of `S_F`
  have hSne : I.S.Nonempty := by
    rw [← Finset.card_pos, I.S_card]
    exact Module.finrank_pos
  obtain ⟨w0, hw0⟩ := hSne
  obtain ⟨𝔩0, h𝔩0, -⟩ := I.cover w0 hw0
  -- the point `P' = [M c₀] P`
  set a : ℤ := M * I.c0 with ha_def
  have ha : a ≠ 0 := mul_ne_zero hM I.c0_ne
  have hP'ne : a • P ≠ 0 := zsmul_ne_zero_of_cmBasis hB ha
  have hP'ker : InKernelOfReduction 𝔩0 E.B (a • P) := by
    rw [ha_def, mul_smul]
    exact (Wave3_FormalLogAndHeight.formalLog_zsmul X E.B 𝔩0 (I.SF_good 𝔩0 h𝔩0).1
      (I.SF_good 𝔩0 h𝔩0).2 _ (I.c0_ker 𝔩0 h𝔩0) M).1
  set N : ℕ := numeratorIdealNorm (rhoE E (a • P))
  have hN : 2 ≤ N := two_le_numeratorIdealNorm 𝔩0 _ hP'ne hP'ker
  set d1 : ℕ := max d1min n.natAbs
  set H : ℕ := N ^ d1
  have hH2 : 2 ^ d1 ≤ H := Nat.pow_le_pow_left hN d1
  set j : ℕ := D * H
  set c : ℤ := I.c0 * ((I.p0 ^ j : ℕ) : ℤ) with hc_def
  have hp0 : 0 < I.p0 := by have := I.two_le_p0; omega
  have hc : c ≠ 0 := mul_ne_zero I.c0_ne (by exact_mod_cast (pow_pos hp0 j).ne')
  have hW : c • P = (I.p0 ^ j) • (I.c0 • P) := by
    rw [hc_def, mul_comm, mul_smul, natCast_zsmul]
  have hWne : c • P ≠ 0 := zsmul_ne_zero_of_cmBasis hB hc
  have hWdepth : ∀ 𝔩 ∈ I.SF, InKernelOfReduction 𝔩 E.B (c • P) ∧
      ((j : ℤ) + 1) ≤ ord 𝔩 (tE E (c • P)) := by
    intro 𝔩 h𝔩
    rw [hW] at hWne ⊢
    exact ord_formalParam_pow_p0 X E.B 𝔩 (I.SF_good 𝔩 h𝔩).1 (I.SF_good 𝔩 h𝔩).2 I.p0
      (I.SF_above 𝔩 h𝔩) _ (I.c0_ker 𝔩 h𝔩) j hWne
  let m : Fin 6 → ℤ := ![a, c, n * c, n, (H : ℤ), (d1 : ℤ)]
  refine ⟨fun i => m i • P, m, ⟨⟨ξ0, hTest a (Dvd.intro _ rfl) ha⟩, ?_⟩, fun _ => rfl, ?_⟩
  · intro 𝔩 hr _
    have h𝔩 := (I.q_ram 𝔩).mp hr
    have hcomp := Wave3_FormalLogAndHeight.formal_mul_completeness X E.B 𝔩
      (I.SF_good 𝔩 h𝔩).1 (I.SF_good 𝔩 h𝔩).2 (c • P) (hWdepth 𝔩 h𝔩).1 n
    simp only [m, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [map_intCast, mul_smul]
    exact hcomp
  · refine ⟨ha, hc, rfl, ?_, ?_, ?_, ?_⟩
    · show (d1min : ℤ) ≤ (d1 : ℤ)
      exact_mod_cast le_max_left _ _
    · show (H : ℤ) = ((numeratorIdealNorm (rhoE E (a • P)) ^ (d1 : ℤ).toNat : ℕ) : ℤ)
      rw [Int.toNat_natCast]
    · show max 1 n.natAbs ≤ 2 ^ (H : ℤ).toNat
      rw [Int.toNat_natCast]
      have h1 : n.natAbs ≤ d1 := le_max_right _ _
      have h2 : d1 < 2 ^ d1 := Nat.lt_two_pow_self
      have h3 : H < 2 ^ H := Nat.lt_two_pow_self
      exact max_le (Nat.one_le_two_pow) (by omega)
    · intro 𝔩 h𝔩
      obtain ⟨hk, hd⟩ := hWdepth 𝔩 h𝔩
      refine ⟨hk, ?_⟩
      show (D : ℤ) * (H : ℤ) ≤ ord 𝔩 (tE E (c • P))
      have : ((j : ℕ) : ℤ) = (D : ℤ) * (H : ℤ) := by push_cast [j]; ring
      omega

end Carrier

/-! ## 5. The `K`-Diophantine presentation of the local part -/

section Presentation

open MvPolynomial

/-- `t = a / b` (with `a / 0 = 0`) as a positive-existential condition. -/
theorem div_spec {F : Type*} [Field F] (a b t : F) :
    ((b ≠ 0 ∧ t * b = a) ∨ (b = 0 ∧ t = 0)) ↔ t = a / b := by
  by_cases hb : b = 0
  · simp [hb]
  · simp only [hb, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    exact ⟨fun h => by rw [← h]; field_simp, fun h => by rw [h]; field_simp⟩

/-- The polynomial presentation over `F` of item (3) of `Nat_K`: the coordinates are the codes
`(flag, x, y)` of `W` (`inl (0, ·)`) and `W'` (`inl (1, ·)`), and the field element `x`
(`inr ()`). The witnesses are `t_E(W)`, `t_E(W')`, `α_W` and the seven variables of Daans's
`∃₇`-formula for `T([a, b)_F, [a, b)_F)`. -/
def PsiF {F : Type*} [Field F] (a b : F) (z : (Fin 2 × Fin 3) ⊕ Unit → F) : Prop :=
  ∃ t1 : F, ∃ t2 : F, ∃ α : F, ∃ y : F, ∃ u1 : F, ∃ u3 : F, ∃ u4 : F, ∃ v1 : F, ∃ v3 : F,
    ∃ v4 : F,
    ((z (Sum.inl (0, 2)) ≠ 0 ∧ t1 * z (Sum.inl (0, 2)) = -z (Sum.inl (0, 1))) ∨
        (z (Sum.inl (0, 2)) = 0 ∧ t1 = 0)) ∧
    ((z (Sum.inl (1, 2)) ≠ 0 ∧ t2 * z (Sum.inl (1, 2)) = -z (Sum.inl (1, 1))) ∨
        (z (Sum.inl (1, 2)) = 0 ∧ t2 = 0)) ∧
    ((t1 ^ 2 ≠ 0 ∧ α * t1 ^ 2 = t2 - z (Sum.inr ()) * t1) ∨ (t1 ^ 2 = 0 ∧ α = 0)) ∧
    u1 ^ 2 + u1 * (y - 2 * u1) - a * (y - 2 * u1) ^ 2 - b * (u3 ^ 2 + u3 * u4 - a * u4 ^ 2)
      = 1 ∧
    v1 ^ 2 + v1 * ((α - y) - 2 * v1) - a * ((α - y) - 2 * v1) ^ 2 -
      b * (v3 ^ 2 + v3 * v4 - a * v4 ^ 2) = 1

theorem psiF_dioph {F : Type*} [Field F] (a b : F) : IsDiophantineOn (PsiF a b) := by
  unfold PsiF
  dioph

variable {K : TotallyRealField} [NumberField K.carrier] {E : MarkedCarrier K} [NumberField E.F]
  {ιb : Type*} [Fintype ιb] {b : Module.Basis ιb K.carrier E.F}

theorem enc_formalParam (W : E.points) :
    -(enc E.B W 1) / enc E.B W 2 = tE E W := by
  cases W with
  | zero => simp [tE, formalParam, enc]
  | some x y h => rfl

/-- `PsiF` on actual codes is item (3) of `Nat_K`, by Daans's Lemma 5.2. -/
theorem psiF_iff (X : ExternalInputs) {P : E.points} (I : RecognitionInputs E b P)
    (W W' : E.points) (xF : E.F) :
    PsiF I.qa I.qb (Sum.elim (fun p : Fin 2 × Fin 3 => enc E.B (![W, W'] p.1) p.2)
      (fun _ => xF)) ↔
      DaansT I.qa I.qb I.qa I.qb (alphaW E xF W W') := by
  rw [X.published.daans_5_2 E.F I.qa I.qb I.qa I.qb I.q_ne I.q_ne I.q_nonreal I.q_nonreal]
  simp only [PsiF, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  have ht1 (t : E.F) := div_spec (-(enc E.B W 1)) (enc E.B W 2) t
  rw [enc_formalParam] at ht1
  have ht2 (t : E.F) := div_spec (-(enc E.B W' 1)) (enc E.B W' 2) t
  rw [enc_formalParam] at ht2
  constructor
  · rintro ⟨t1, t2, α, y, u1, u3, u4, v1, v3, v4, h1, h2, h3, h4, h5⟩
    rw [ht1] at h1
    rw [ht2] at h2
    subst h1 h2
    have hα : α = alphaW E xF W W' := (div_spec _ _ _).mp h3
    subst hα
    exact ⟨y, ⟨u1, u3, u4, h4⟩, ⟨v1, v3, v4, h5⟩⟩
  · rintro ⟨y, ⟨u1, u3, u4, h4⟩, ⟨v1, v3, v4, h5⟩⟩
    exact ⟨tE E W, tE E W', alphaW E xF W W', y, u1, u3, u4, v1, v3, v4, (ht1 _).mpr rfl,
      (ht2 _).mpr rfl, (div_spec _ _ _).mpr rfl, h4, h5⟩

variable (b) in
/-- The `b`-coordinates of `(W, W', x)` as polynomials in the coordinates `v` of
`(x, A₀, …, A₅)`: `W = A₁`, `W' = A₂`, and `x ↦ x · b.repr 1`. -/
noncomputable def subst2 :
    ((Fin 2 × Fin 3) ⊕ Unit) × ιb → MvPolynomial (Unit ⊕ (Fin 6 × (Fin 3 × ιb))) K.carrier
  | (Sum.inl (i, r), j) => X (Sum.inr (![1, 2] i, (r, j)))
  | (Sum.inr _, j) => C (b.repr 1 j) * X (Sum.inl ())

theorem assemble_subst2 (v : Unit ⊕ (Fin 6 × (Fin 3 × ιb)) → K.carrier) (A : Fin 6 → E.points)
    (hA : ∀ i r, (pointCodingK E b).e (A i) r = v (Sum.inr (i, r))) :
    Sec6_FieldRestriction.assemble b (fun p => eval v (subst2 b p)) =
      Sum.elim (fun p : Fin 2 × Fin 3 => enc E.B (![A 1, A 2] p.1) p.2)
        (fun _ => algebraMap K.carrier E.F (v (Sum.inl ()))) := by
  funext q
  rcases q with ⟨i, r⟩ | u
  · simp only [Sec6_FieldRestriction.assemble, subst2, eval_X, Sum.elim_inl]
    have h : ∀ j, v (Sum.inr (![1, 2] i, (r, j))) = b.repr (enc E.B (![A 1, A 2] i) r) j := by
      intro j
      fin_cases i
      · exact (hA 1 (r, j)).symm
      · exact (hA 2 (r, j)).symm
    simp only [h]
    exact b.sum_repr _
  · simp only [Sec6_FieldRestriction.assemble, subst2, eval_mul, eval_C, eval_X, Sum.elim_inr]
    calc ∑ j, (b.repr 1 j * v (Sum.inl ())) • b j
        = v (Sum.inl ()) • ∑ j, b.repr 1 j • b j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm, mul_smul]
      _ = algebraMap K.carrier E.F (v (Sum.inl ())) := by
          rw [b.sum_repr, Algebra.algebraMap_eq_smul_one]

/-- **The local part of `Nat_K` is Diophantine over `K`**, jointly in `x` and the
`pointCodingK` coordinates of `A`: item (2) from the `K`-Diophantine presentation of the
one-input test, item (3) from Daans's Lemma 5.2 over `F` restricted to `K`. -/
theorem loc_dioph (Xe : ExternalInputs) {P : E.points} (I : RecognitionInputs E b P) :
    IsDiophantineOn (fun v : Unit ⊕ (Fin 6 × (Fin 3 × ιb)) → K.carrier =>
      ∃ A : Fin 6 → E.points, (∀ i r, (pointCodingK E b).e (A i) r = v (Sum.inr (i, r))) ∧
        Loc I (v (Sum.inl ())) A) := by
  classical
  set Cd := pointCodingK E b with hCd
  have hc : IsDiophantineOn (fun v : Unit ⊕ (Fin 6 × (Fin 3 × ιb)) → K.carrier =>
      ∃ A : Fin 6 → E.points, (∀ i r, Cd.e (A i) r = v (Sum.inr (i, r))) ∧ True) :=
    (Coding.Dioph.univ (C := Cd) (Fin 6)).reindex Sum.inr
  let sA : Unit ⊕ (Fin 3 × ιb) →
      MvPolynomial ((Unit ⊕ (Fin 6 × (Fin 3 × ιb))) ⊕ Unit) K.carrier :=
    Sum.elim (fun _ => X (Sum.inr ())) (fun r => X (Sum.inl (Sum.inr (0, r))))
  let sB : Unit ⊕ (Fin 3 × ιb) →
      MvPolynomial ((Unit ⊕ (Fin 6 × (Fin 3 × ιb))) ⊕ Unit) K.carrier :=
    Sum.elim (fun _ => X (Sum.inr ()) + X (Sum.inl (Sum.inl ())))
      (fun r => X (Sum.inl (Sum.inr (0, r))))
  have h1 := IsDiophantineOn.exists_tuple (τ := Unit)
    ((I.test_dioph.pullback sA).and (I.test_dioph.pullback sB))
  have h2 := (dio_restrict b (psiF_dioph I.qa I.qb)).pullback (subst2 b)
  refine ((hc.and h1).and h2).congr fun v => ?_
  simp only [sA, sB, Sum.elim_inl, Sum.elim_inr, eval_X, map_add, and_true]
  constructor
  · rintro ⟨⟨⟨A, hA⟩, ⟨y, ⟨B1, hB1, hT1⟩, ⟨B2, hB2, hT2⟩⟩⟩, hpsi⟩
    have e1 : B1 = A 0 := Cd.inj (funext fun r => (hB1 r).trans (hA 0 r).symm)
    have e2 : B2 = A 0 := Cd.inj (funext fun r => (hB2 r).trans (hA 0 r).symm)
    subst e1 e2
    refine ⟨A, hA, ⟨y (), hT1, ?_⟩, ?_⟩
    · simpa only [add_comm] using hT2
    · rw [assemble_subst2 v A hA] at hpsi
      exact (psiF_iff Xe I (A 1) (A 2) _).mp hpsi
  · rintro ⟨A, hA, ⟨ξ0, hT1, hT2⟩, hD⟩
    refine ⟨⟨⟨A, hA⟩, ⟨fun _ => ξ0, ⟨A 0, fun r => hA 0 r, hT1⟩,
      ⟨A 0, fun r => hA 0 r, by simpa only [add_comm] using hT2⟩⟩⟩, ?_⟩
    rw [assemble_subst2 v A hA]
    exact (psiF_iff Xe I (A 1) (A 2) _).mpr hD

end Presentation

/-! ## 6. Construction of `RecognitionPremise` -/

section Assembly

open TotallyRealH10.Wave3_SquaringAndRecognition

/-- A number-field instance on the carrier field from the glue's instances. -/
theorem numberField_of_finite {K : TotallyRealField} (E : MarkedCarrier K) [CharZero E.F]
    [Module.Finite ℚ E.F] : NumberField E.F := ⟨⟩

theorem exists_t0 (c : ℝ) {p0 : ℕ} (hp : 2 ≤ p0) : ∃ t0 : ℕ, c < (t0 : ℝ) * Real.log p0 := by
  have hlog : 0 < Real.log p0 := Real.log_pos (by exact_mod_cast hp)
  obtain ⟨t0, ht⟩ := exists_nat_gt (c / Real.log p0)
  exact ⟨t0, by rwa [div_lt_iff₀ hlog] at ht⟩

variable {K : TotallyRealField} [NumberField K.carrier] {E : MarkedCarrier K} [NumberField E.F]
  {ιb : Type*} [Fintype ιb] {b : Module.Basis ιb K.carrier E.F}

/-- **`RecognitionPremise` from the primitive inputs.** The local predicate is items (2)–(3) of
§7.2 (`Loc`), the index relation is `NatRel` with `t₀ > (C₂ + 2 log 2)/log p₀` and
`d₁ = ⌈[K:ℚ] κ⌉`; Diophantineness is `loc_dioph`, soundness is `loc_sound` (formal group,
Daans, valuation descent, one-input test), completeness is `loc_complete` (formal group depth
growth under `[p₀]`, common shift). -/
noncomputable def recognitionPremise_of_inputs (Xe : ExternalInputs) {P Q : E.points}
    (hB : CMBasis E P Q) (I : RecognitionInputs E b P) : RecognitionPremise E b P :=
  let t0 : ℕ := Classical.choose
    (exists_t0 ((2 * I.CH + Real.log 2) + 2 * Real.log 2) I.two_le_p0)
  have ht0 : (2 * I.CH + Real.log 2) + 2 * Real.log 2 < (t0 : ℝ) * Real.log (I.p0 : ℝ) :=
    Classical.choose_spec (exists_t0 ((2 * I.CH + Real.log 2) + 2 * Real.log 2) I.two_le_p0)
  let d1min : ℕ := ⌈(Module.finrank ℚ K.carrier : ℝ) * I.κ⌉₊
  have hd1 : (Module.finrank ℚ K.carrier : ℝ) * I.κ ≤ d1min := Nat.le_ceil _
  { ι := Fin 6
    Loc := Loc I
    loc_dioph := loc_dioph Xe I
    idx := id
    Rel := NatRel E P I.SF (I.eF * t0) d1min
    rel_re := I.rel_re _ _
    sound := fun x A m hL hA hm =>
      ⟨m 3, loc_sound Xe hB I t0 ht0 d1min hd1 x A m hL hA hm⟩
    complete := fun n => loc_complete Xe hB I _ _ n }

/-- **Theorem 7.1 (native integers are Diophantine) from the primitive inputs.** -/
theorem theorem_7_1_of_inputs (Xe : ExternalInputs) (P Q : E.points) (hB : CMBasis E P Q)
    (Sq : E.points → E.points → Prop) (hSq : IsDiophSquaring E b P Q Sq)
    (I : RecognitionInputs E b P) :
    IsDiophantine (fun x : K.carrier => ∃ n : ℤ, x = n) :=
  theorem_7_1_natK E b Xe.published.dprm P Q hB Sq hSq (recognitionPremise_of_inputs Xe hB I)

end Assembly

/-! ## 7. The residual glue with `recognition` replaced by its primitive inputs -/

section Glue

open TotallyRealH10.Wave3_SquaringAndRecognition
open TotallyRealH10.Wave3_CarrierAndFrobenius (ofNumberField)

/-- `Wave4_FinalAssembly.ResidualClassicalGlue` with the field `recognition`
(`RecognitionPremise`) replaced by `recognitionInputs` (`RecognitionInputs`). -/
structure ResidualClassicalGlueW5 (K : Type) [Field K] [NumberField K] : Type 1 where
  carrier : MarkedCarrier (ofNumberField K)
  [charZeroF : CharZero carrier.F]
  [finiteF : Module.Finite ℚ carrier.F]
  ιb : Type
  [fintypeιb : Fintype ιb]
  basis : Module.Basis ιb (ofNumberField K).carrier carrier.F
  cmRankOne : ConcreteCMRankOne carrier
  tubeGate : ∀ P Q : carrier.points, CMBasis carrier P Q →
    TubeGateSquaringPremise carrier basis P Q
  recognitionInputs : ∀ P Q : carrier.points, CMBasis carrier P Q →
    @RecognitionInputs (ofNumberField K) _ carrier (numberField_of_finite carrier) ιb _ basis P

attribute [instance] ResidualClassicalGlueW5.charZeroF ResidualClassicalGlueW5.finiteF
  ResidualClassicalGlueW5.fintypeιb

variable {K : Type} [Field K] [NumberField K]

/-- **Elimination of `ResidualClassicalGlue.recognition`.** -/
noncomputable def ResidualClassicalGlueW5.toGlue (Xe : ExternalInputs)
    (G : ResidualClassicalGlueW5 K) : Wave4_FinalAssembly.ResidualClassicalGlue K :=
  letI := numberField_of_finite G.carrier
  { carrier := G.carrier
    ιb := G.ιb
    basis := G.basis
    cmRankOne := G.cmRankOne
    tubeGate := G.tubeGate
    recognition := fun _ _ hB => recognitionPremise_of_inputs Xe hB (G.recognitionInputs _ _ hB) }

/-- `ℤ` is Diophantine in `K`, with `recognition` replaced by its primitive inputs. -/
theorem natIntegers_isDiophantine_W5 (Xe : ExternalInputs) (G : ResidualClassicalGlueW5 K) :
    IsDiophantine (fun x : K => ∃ n : ℤ, x = (n : K)) :=
  Wave4_FinalAssembly.natIntegers_isDiophantine_master Xe (G.toGlue Xe)

/-- **Theorem 1.1** with `recognition` replaced by its primitive inputs. -/
theorem theorem_1_1_W5 [NumberField.IsTotallyReal K] (Xe : ExternalInputs)
    (G : ResidualClassicalGlueW5 K) : Theorem1_1_Statement K :=
  Wave4_FinalAssembly.theorem_1_1_master Xe (G.toGlue Xe)

/-- **Theorem 1.1, both forms**, with `recognition` replaced by its primitive inputs. -/
theorem theorem_1_1_full_W5 [NumberField.IsTotallyReal K] (Xe : ExternalInputs)
    (G : ResidualClassicalGlueW5 K) :
    Theorem1_1_Statement K ∧
      ∃ (s : ℕ), 0 < s ∧ ∃ (D4 : MvPolynomial (Fin (s + 1)) ℤ),
        D4.totalDegree ≤ 4 ∧
        Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D4 ∧
        (∀ n : ℤ, ∃ w : Fin s → ℤ, D4.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
        (∀ (R : Subring K) (x : R),
          (∃ n : ℤ, x = (n : R)) ↔
            ∃ w : Fin s → R, D4.eval₂ (Int.castRingHom R) (Fin.cons x w) = 0) :=
  Wave4_FinalAssembly.theorem_1_1_full_master Xe (G.toGlue Xe)

end Glue

end TotallyRealH10.Wave5_RecognitionElimination


#print axioms TotallyRealH10.Wave5_RecognitionElimination.le_exp_neg_one_of_lt_one
#print axioms TotallyRealH10.Wave5_RecognitionElimination.valuation_formalParam_lt_one
#print axioms TotallyRealH10.Wave5_RecognitionElimination.valuation_formalParam_nsmul_p0
#print axioms TotallyRealH10.Wave5_RecognitionElimination.depth_pow_p0
#print axioms TotallyRealH10.Wave5_RecognitionElimination.ord_formalParam_pow_p0
#print axioms TotallyRealH10.Wave5_RecognitionElimination.two_le_numeratorIdealNorm
#print axioms TotallyRealH10.Wave5_RecognitionElimination.loc_sound
#print axioms TotallyRealH10.Wave5_RecognitionElimination.loc_complete
#print axioms TotallyRealH10.Wave5_RecognitionElimination.div_spec
#print axioms TotallyRealH10.Wave5_RecognitionElimination.psiF_dioph
#print axioms TotallyRealH10.Wave5_RecognitionElimination.psiF_iff
#print axioms TotallyRealH10.Wave5_RecognitionElimination.assemble_subst2
#print axioms TotallyRealH10.Wave5_RecognitionElimination.loc_dioph
#print axioms TotallyRealH10.Wave5_RecognitionElimination.recognitionPremise_of_inputs
#print axioms TotallyRealH10.Wave5_RecognitionElimination.theorem_7_1_of_inputs
#print axioms TotallyRealH10.Wave5_RecognitionElimination.ResidualClassicalGlueW5.toGlue
#print axioms TotallyRealH10.Wave5_RecognitionElimination.natIntegers_isDiophantine_W5
#print axioms TotallyRealH10.Wave5_RecognitionElimination.theorem_1_1_W5
#print axioms TotallyRealH10.Wave5_RecognitionElimination.theorem_1_1_full_W5
#print axioms TotallyRealH10.Wave5_RecognitionElimination.exists_place_above
#print axioms TotallyRealH10.Wave5_RecognitionElimination.RecognitionInputs.cover
#print axioms TotallyRealH10.Wave5_RecognitionElimination.exists_placesAbove
