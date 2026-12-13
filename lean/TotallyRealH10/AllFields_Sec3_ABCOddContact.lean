import TotallyRealH10.Sec7_NumberFieldRecognition
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

set_option autoImplicit false

/-!
# Jaswal–Ryan §3 over every number field

Everything below is stated for an arbitrary number field `K`; there is no `IsTotallyReal`.

1. `SharpHigherABC` is the verbatim statement of OpenAI's
   `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` (comparator challenge
   `ComparatorChallenges/SharpHigherABC.lean`), built from Mathlib's `Height.logHeight`.
   `abc_single_exponent` specializes it at `n = 2`, `ε = 1/3`, `b = 1`, `u = 1`, `F = E = K`,
   `a = ![x, 1 - x, -1]`.
2. The degree-six Belyi map `t` of (3.1), Lemma 3.1(a) (via `Height.logHeight_eval_ge` and
   explicit Bézout cofactors), the local unit property of Lemma 3.1(b), the parity count
   (3.2) and Proposition 3.2.
3. Theorem B's height bound with `κ = 1`, and the order-one form `κ = 1/d` (`e = 1`).
4. The direct `ℙ¹` specialization of truncated Vojta with `m` rational marks, bypassing `t`.
-/

namespace TotallyRealH10.AllFields_Sec3_ABCOddContact

open IsDedekindDomain NumberField
open TotallyRealH10.Sec7_NumberFieldRecognition
open scoped BigOperators NumberField

/-! ## 1. The verbatim `sharp_higher_abc` statement -/

section Verbatim

/-- Verbatim from `ComparatorChallenges/SharpHigherABC.lean`. -/
noncomputable def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

/-- Verbatim from `ComparatorChallenges/SharpHigherABC.lean`. -/
noncomputable def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

/-- Verbatim from `ComparatorChallenges/SharpHigherABC.lean`. -/
noncomputable def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

/-- Verbatim from `ComparatorChallenges/SharpHigherABC.lean`. -/
noncomputable def tupleHeight {ι E : Type} [Field E] [NumberField E] (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

open Classical in
/-- Verbatim from `ComparatorChallenges/SharpHigherABC.lean`. -/
noncomputable def radical {ι E : Type} [Field E] [NumberField E] (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

/-- Verbatim from `ComparatorChallenges/SharpHigherABC.lean`. -/
noncomputable def ratioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E]
    (a : ι → E) : IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

/-- The exact type of `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`. -/
def SharpHigherABC : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
          [Algebra F E] (a : Fin (n+1) → E),
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F

end Verbatim

section Bridge

variable {K : Type} [Field K] [NumberField K]

/-- The radical `R_K(x)` of (1.1), as the radical of the three-term relation
`x + (1 - x) + (-1) = 0`. -/
noncomputable def radicalK (x : K) : ℝ := radical ![x, 1 - x, -1]

theorem radicalK_nonneg (x : K) : 0 ≤ radicalK x := by
  unfold radicalK radical
  refine finsum_nonneg fun v => ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem weilHeight_le_tupleHeight (x : K) :
    genuineWeilHeight K x ≤ tupleHeight ![x, 1 - x, -1] := by
  unfold genuineWeilHeight tupleHeight
  gcongr
  have h1 : Height.logHeight₁ x = Height.logHeight ![x, -1] := by
    rw [← Height.logHeight₁_div_eq_logHeight, div_neg, div_one, Height.logHeight₁_neg]
  have h2 : (![x, -1] : Fin 2 → K) = ![x, 1 - x, -1] ∘ ![0, 2] := by
    funext i; fin_cases i <;> rfl
  rw [h1, h2]
  exact Height.logHeight_comp_le _ _

theorem finrank_ratioField_self_le (a : Fin 3 → K) :
    Module.finrank K (ratioField K a) ≤ 1 := by
  have h := Submodule.finrank_le (ratioField K a).toSubalgebra.toSubmodule
  rw [Module.finrank_self] at h
  exact h

/-- **Target 1.** `sharp_higher_abc` at `n = 2`, `ε = 1/3`, `b = 1`, `u = 1`, `F = E = K`,
`a = ![x, 1 - x, -1]` gives the single-exponent `abc` inequality `h(x) ≤ (4/3) R_K(x) + C_K`
over an arbitrary number field. -/
theorem abc_single_exponent (habc : SharpHigherABC) :
    ∃ C : ℝ, ∀ x : K, x ≠ 0 → x ≠ 1 →
      genuineWeilHeight K x ≤ (4 / 3 : ℝ) * radicalK x + C := by
  obtain ⟨P, -, -, hP2, hP⟩ := habc 2 le_rfl (1 / 3) (by norm_num) 1 le_rfl
  obtain ⟨C, hC⟩ := hP 1 one_pos
  refine ⟨(4 / 3) * charge K K + C * cost 1 K, fun x hx0 hx1 => ?_⟩
  have hsum : ∑ i, (![x, 1 - x, -1] : Fin 3 → K) i = 0 := by
    simp [Fin.sum_univ_succ]; ring
  have hne : ∀ i, (![x, 1 - x, -1] : Fin 3 → K) i ≠ 0 := by
    intro i
    fin_cases i
    · simpa using hx0
    · simpa [sub_eq_zero] using hx1.symm
    · simp
  have haeval : MvPolynomial.aeval ((![x, 1 - x, -1] : Fin 3 → K) ∘ Fin.castSucc) P ≠ 0 := by
    rw [hP2 rfl]; simp
  have h := hC K K ![x, 1 - x, -1] hsum hne haeval (finrank_ratioField_self_le _)
  have hle := weilHeight_le_tupleHeight x
  unfold radicalK
  linarith

/-- `R_K(x)` is the paper's radical: a prime counts exactly when `x`, `1 - x` or `1/x`
vanishes there, i.e. when `v(x) = v(1 - x) = 1` fails. -/
theorem radicalK_eq (x : K) :
    radicalK x = ∑ᶠ v : HeightOneSpectrum (𝓞 K),
      if v.valuation K x = 1 ∧ v.valuation K (1 - x) = 1 then 0
      else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ K := by
  classical
  unfold radicalK radical
  congr 1
  funext v
  have hiff : (∀ i j, v.valuation K ((![x, 1 - x, -1] : Fin 3 → K) i) =
      v.valuation K ((![x, 1 - x, -1] : Fin 3 → K) j)) ↔
      (v.valuation K x = 1 ∧ v.valuation K (1 - x) = 1) := by
    constructor
    · intro h
      have h1 := h 0 2
      have h2 := h 1 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Valuation.map_neg, Valuation.map_one] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ i j
      fin_cases i <;> fin_cases j <;> simp [h1, h2]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

end Bridge

/-! ## 2. Local valuations, contact sets and the parity count -/

section Local

open Classical

variable {K : Type} [Field K] [NumberField K]

theorem valuation_intCast_le_one (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    v.valuation K (n : K) ≤ 1 := by
  convert v.valuation_le_one (n : 𝓞 K) using 2
  simp

theorem one_lt_absNorm (v : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

theorem log_absNorm_pos (v : HeightOneSpectrum (𝓞 K)) :
    0 < Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast one_lt_absNorm v)

theorem ord_pos_iff (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0) :
    0 < ord v y ↔ v.valuation K y < 1 := by
  rw [valuation_eq_of_ne_zero v hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem one_le_valuation_of_ord_nonpos (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (h : ord v y ≤ 0) : 1 ≤ v.valuation K y := by
  rw [valuation_eq_of_ne_zero v hy, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem finite_contact {y : K} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | 0 < ord v y}.Finite := by
  have hfin : (Function.mulSupport (fun w : FinitePlace K => w y⁻¹)).Finite :=
    FinitePlace.hasFiniteMulSupport (inv_ne_zero hy)
  let e := FinitePlace.equivHeightOneSpectrum (K := K)
  refine (hfin.preimage e.symm.injective.injOn).subset ?_
  intro v hv
  simp only [Set.mem_preimage, Function.mem_mulSupport]
  intro h1
  change FinitePlace.mk v y⁻¹ = 1 at h1
  have h2 := log_finitePlace_inv v hy
  rw [h1, Real.log_one] at h2
  have h3 : (0 : ℝ) < (ord v y : ℝ) := by exact_mod_cast (show 0 < ord v y from hv)
  nlinarith [log_absNorm_pos v]

open Classical in
/-- The finite set of primes at which `y` has a zero. -/
noncomputable def contactSet (y : K) : Finset (HeightOneSpectrum (𝓞 K)) :=
  if hy : y = 0 then ∅ else (finite_contact hy).toFinset

theorem mem_contactSet {y : K} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ contactSet y ↔ 0 < ord v y := by
  simp [contactSet, hy]

theorem oddNorm_eq_finprod (S : Finset (HeightOneSpectrum (𝓞 K))) {y : K} (hy : y ≠ 0) :
    genuineOddContactNorm K S y = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      (if v ∉ S ∧ 0 < ord v y ∧ Odd (ord v y) then (Ideal.absNorm v.asIdeal : ℝ) else 1) := by
  rw [genuineOddContactNorm, dite_eq_right hy]
  congr 1
  funext v
  simp only [ord, dite_eq_right hy]

theorem oddNorm_eq_prod (S : Finset (HeightOneSpectrum (𝓞 K))) {y : K} (hy : y ≠ 0) :
    genuineOddContactNorm K S y = ∏ v ∈ contactSet y,
      (if v ∉ S ∧ 0 < ord v y ∧ Odd (ord v y) then (Ideal.absNorm v.asIdeal : ℝ) else 1) := by
  rw [oddNorm_eq_finprod S hy]
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  rw [Function.mem_mulSupport] at hv
  rw [Finset.mem_coe, mem_contactSet hy]
  by_contra h
  exact hv (ite_eq_right (fun hc => h hc.2.1))

theorem log_oddNorm_eq (S : Finset (HeightOneSpectrum (𝓞 K))) {y : K} (hy : y ≠ 0) :
    Real.log (genuineOddContactNorm K S y) = ∑ v ∈ contactSet y,
      (if v ∉ S ∧ 0 < ord v y ∧ Odd (ord v y) then Real.log (Ideal.absNorm v.asIdeal : ℝ)
        else 0) := by
  rw [oddNorm_eq_prod S hy, Real.log_prod]
  · refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  · intro v _
    split_ifs
    · exact_mod_cast (one_lt_absNorm v).ne_bot
    · exact one_ne_zero

theorem log_oddNorm_nonneg (S : Finset (HeightOneSpectrum (𝓞 K))) {y : K} (hy : y ≠ 0) :
    0 ≤ Real.log (genuineOddContactNorm K S y) := by
  rw [log_oddNorm_eq S hy]
  refine Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact (log_absNorm_pos v).le
  · exact le_rfl

theorem oddNorm_pos (S : Finset (HeightOneSpectrum (𝓞 K))) (y : K) :
    0 < genuineOddContactNorm K S y := by
  by_cases hy : y = 0
  · simp [genuineOddContactNorm, hy]
  rw [oddNorm_eq_prod S hy]
  refine Finset.prod_pos fun v _ => ?_
  split_ifs
  · exact_mod_cast (one_lt_absNorm v).trans' Nat.one_pos |>.trans_le' le_rfl
  · exact one_pos

theorem one_le_oddNorm (S : Finset (HeightOneSpectrum (𝓞 K))) (y : K) :
    1 ≤ genuineOddContactNorm K S y := by
  by_cases hy : y = 0
  · simp [genuineOddContactNorm, hy]
  have h := log_oddNorm_nonneg S hy
  rw [Real.log_nonneg_iff (oddNorm_pos S y)] at h
  exact h

/-- **The parity count** (proof of (3.2), after Pasten–Vidaux): a prime outside `S` at which
`y` vanishes to order `a ≥ 1` satisfies `1 ≤ a/2 + [a odd]/2`. -/
theorem parity_count (S : Finset (HeightOneSpectrum (𝓞 K))) {y : K} (hy : y ≠ 0) :
    ∑ v ∈ (contactSet y).filter (· ∉ S), Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (1 / 2) * Height.logHeight₁ y + (1 / 2) * Real.log (genuineOddContactNorm K S y) := by
  classical
  have hA := finite_order_sum_le_logHeight (contactSet y) hy
  rw [log_oddNorm_eq S hy, Finset.sum_filter]
  have key : ∀ v ∈ contactSet y,
      (if v ∉ S then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
        (1 / 2) * ((ord v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) +
        (1 / 2) * (if v ∉ S ∧ 0 < ord v y ∧ Odd (ord v y) then
          Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) := by
    intro v hv
    have ha : 0 < ord v y := (mem_contactSet hy v).1 hv
    have hL := log_absNorm_pos v
    have haR : (1 : ℝ) ≤ (ord v y : ℝ) := by exact_mod_cast ha
    by_cases hS : v ∉ S
    · rw [ite_eq_left hS]
      rcases Int.even_or_odd (ord v y) with ⟨k, hk⟩ | hodd
      · have h2 : (2 : ℝ) ≤ (ord v y : ℝ) := by
          have : (2 : ℤ) ≤ ord v y := by omega
          exact_mod_cast this
        have hne : ¬ (v ∉ S ∧ 0 < ord v y ∧ Odd (ord v y)) := by
          rintro ⟨-, -, ho⟩
          exact (Int.not_odd_iff_even.2 ⟨k, hk⟩) ho
        rw [ite_eq_right hne]
        nlinarith
      · rw [ite_eq_left ⟨hS, ha, hodd⟩]
        nlinarith
    · rw [ite_eq_right hS, ite_eq_right (fun h => hS h.1)]
      have : 0 ≤ (ord v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by positivity
      linarith
  calc _ ≤ ∑ v ∈ contactSet y, ((1 / 2) * ((ord v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) +
        (1 / 2) * (if v ∉ S ∧ 0 < ord v y ∧ Odd (ord v y) then
          Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0)) := Finset.sum_le_sum key
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by gcongr

/-- A pointwise splitting bound for nonnegative finite sums over the primes. -/
theorem finsum_le_split {V : Type*} (f a b : V → ℝ) (S C : Finset V) (hf0 : ∀ v, 0 ≤ f v)
    (hf : ∀ v, f v ≤ (if v ∈ S then a v else 0) + (if v ∈ C ∧ v ∉ S then b v else 0)) :
    ∑ᶠ v, f v ≤ ∑ v ∈ S, a v + ∑ v ∈ C.filter (· ∉ S), b v := by
  classical
  have hsupp : Function.support f ⊆ ↑(S ∪ C) := by
    intro v hv
    by_contra h
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at h
    have h1 := hf v
    rw [ite_eq_right h.1, ite_eq_right (fun hc => h.2 hc.1)] at h1
    exact hv (le_antisymm (by simpa using h1) (hf0 v))
  rw [finsum_eq_sum_of_support_subset f hsupp]
  calc _ ≤ ∑ v ∈ S ∪ C, ((if v ∈ S then a v else 0) + (if v ∈ C ∧ v ∉ S then b v else 0)) :=
        Finset.sum_le_sum fun v _ => hf v
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      congr 1
      · congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      · congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_union]; tauto

/-- Product of finitely many valuations `≤ 1` that is `≥ 1` forces every factor to be `1`. -/
theorem eq_one_of_prod {ι : Type*} (s : Finset ι) (f : ι → WithZero (Multiplicative ℤ))
    (hle : ∀ i ∈ s, f i ≤ 1) (hge : 1 ≤ ∏ i ∈ s, f i) : ∀ i ∈ s, f i = 1 := by
  classical
  intro i hi
  refine le_antisymm (hle i hi) ?_
  rw [← Finset.mul_prod_erase s f hi] at hge
  have h2 : ∏ j ∈ s.erase i, f j ≤ 1 :=
    Finset.prod_le_one fun j hj => hle j (Finset.mem_of_mem_erase hj)
  calc (1 : WithZero (Multiplicative ℤ)) ≤ _ := hge
    _ ≤ f i * 1 := mul_le_mul' le_rfl h2
    _ = f i := mul_one _

end Local

/-! ## 3. The degree-six Belyi map and Proposition 3.2 -/

section BelyiAlgebra

variable {K : Type} [Field K]

/-- `G_Θ(x) = ∏_{θ ∈ Θ} (x - θ)`. -/
def GΘ (Θ : Finset ℤ) (x : K) : K := ∏ θ ∈ Θ, (x - (θ : K))

/-- The eight rational points `Θ` above `0, 1, ∞`. -/
def Θ8 : Finset ℤ := {-42, -35, -21, -15, -14, -7, 0, 21}

theorem card_Θ8 : Θ8.card = 8 := by decide

theorem G8_eq (x : K) : GΘ Θ8 x =
    x * (x + 21) * (x + 7) * (x + 15) * (x + 42) * (x - 21) * (x + 14) * (x + 35) := by
  simp [GΘ, Θ8]
  ring

/-- Numerator `8x(x+21)^5` of `t`. -/
def Pb (x : K) : K := 8 * x * (x + 21) ^ 5
/-- Denominator `7(x+7)^3(x+15)(x+42)^2` of `t`. -/
def Qb (x : K) : K := 7 * (x + 7) ^ 3 * (x + 15) * (x + 42) ^ 2
/-- `(x-21)^3(x+14)^2(x+35)`, so that `1 - t = -Rb/Qb`. -/
def Rb (x : K) : K := (x - 21) ^ 3 * (x + 14) ^ 2 * (x + 35)

/-- The Belyi map (3.1). -/
def belyi (x : K) : K := Pb x / Qb x

theorem Qb_sub_Pb (x : K) : Qb x - Pb x = -Rb x := by
  unfold Qb Pb Rb; ring

theorem one_sub_belyi {x : K} (hQ : Qb x ≠ 0) : 1 - belyi x = -Rb x / Qb x := by
  rw [belyi, ← Qb_sub_Pb, eq_div_iff hQ, sub_mul, one_mul, div_mul_cancel₀ _ hQ]

theorem factors_ne_zero [CharZero K] {x : K} (hG : GΘ Θ8 x ≠ 0) : Pb x ≠ 0 ∧ Qb x ≠ 0 ∧ Rb x ≠ 0 := by
  rw [G8_eq] at hG
  simp only [mul_ne_zero_iff] at hG
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h21⟩, h7⟩, h15⟩, h42⟩, hm21⟩, h14⟩, h35⟩ := hG
  refine ⟨?_, ?_, ?_⟩ <;> simp [Pb, Qb, Rb, *]

theorem belyi_ne_zero [CharZero K] {x : K} (hG : GΘ Θ8 x ≠ 0) : belyi x ≠ 0 := by
  obtain ⟨hP, hQ, -⟩ := factors_ne_zero hG
  exact div_ne_zero hP hQ

theorem belyi_ne_one [CharZero K] {x : K} (hG : GΘ Θ8 x ≠ 0) : belyi x ≠ 1 := by
  obtain ⟨-, hQ, hR⟩ := factors_ne_zero hG
  intro h
  have h' : 1 - belyi x = 0 := by rw [h, sub_self]
  rw [one_sub_belyi hQ, div_eq_zero_iff, neg_eq_zero] at h'
  tauto

end BelyiAlgebra

section Belyi

variable {K : Type} [Field K] [NumberField K]

/-- **Lemma 3.1(b), unit part.** At a prime with `v(2) = v(7) = 1` at which `G(x)` has no
zero, `t(x)` and `1 - t(x)` are units. -/
theorem belyi_units (v : HeightOneSpectrum (𝓞 K)) (h2 : v.valuation K 2 = 1)
    (h7 : v.valuation K 7 = 1) {x : K} (hG : GΘ Θ8 x ≠ 0) (hord : ord v (GΘ Θ8 x) ≤ 0) :
    v.valuation K (belyi x) = 1 ∧ v.valuation K (1 - belyi x) = 1 := by
  obtain ⟨-, hQ, -⟩ := factors_ne_zero hG
  have h8 : v.valuation K 8 = 1 := by
    rw [show (8 : K) = 2 ^ 3 by norm_num, map_pow, h2, one_pow]
  rw [one_sub_belyi hQ, belyi, map_div₀, map_div₀, Valuation.map_neg]
  by_cases hx : v.valuation K x ≤ 1
  · have hint : ∀ θ ∈ Θ8, v.valuation K (x - (θ : K)) ≤ 1 :=
      fun θ _ => Valuation.map_sub_le _ hx (valuation_intCast_le_one v θ)
    have hge : 1 ≤ ∏ θ ∈ Θ8, v.valuation K (x - (θ : K)) := by
      rw [← map_prod]
      exact one_le_valuation_of_ord_nonpos v hG hord
    have hθ := eq_one_of_prod Θ8 _ hint hge
    have e0 := hθ 0 (by decide)
    have e1 := hθ (-21) (by decide)
    have e2 := hθ (-7) (by decide)
    have e3 := hθ (-15) (by decide)
    have e4 := hθ (-42) (by decide)
    have e5 := hθ 21 (by decide)
    have e6 := hθ (-14) (by decide)
    have e7 := hθ (-35) (by decide)
    push_cast at e0 e1 e2 e3 e4 e5 e6 e7
    simp only [sub_neg_eq_add, sub_zero] at e0 e1 e2 e3 e4 e5 e6 e7
    simp only [Pb, Qb, Rb, map_mul, map_pow, h8, h7, e0, e1, e2, e3, e4, e5, e6, e7, one_pow,
      mul_one, div_one, and_self]
  · rw [not_le] at hx
    have hx0 : v.valuation K x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have hc : ∀ c : ℤ, v.valuation K (x + (c : K)) = v.valuation K x := fun c =>
      Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt (valuation_intCast_le_one v c) hx)
    have a21 := hc 21
    have a7 := hc 7
    have a15 := hc 15
    have a42 := hc 42
    have a14 := hc 14
    have a35 := hc 35
    have am21 := hc (-21)
    push_cast at a21 a7 a15 a42 a14 a35 am21
    rw [← sub_eq_add_neg] at am21
    have hP : v.valuation K (Pb x) = v.valuation K x ^ 6 := by
      simp only [Pb, map_mul, map_pow, h8, a21, one_mul]
      rw [← pow_succ']
    have hQ' : v.valuation K (Qb x) = v.valuation K x ^ 6 := by
      simp only [Qb, map_mul, map_pow, h7, a7, a15, a42, one_mul]
      rw [← pow_succ, ← pow_add]
    have hR : v.valuation K (Rb x) = v.valuation K x ^ 6 := by
      simp only [Rb, map_mul, map_pow, am21, a14, a35]
      rw [← pow_add, ← pow_succ]
    rw [hP, hQ', hR, div_self (pow_ne_zero _ hx0)]
    exact ⟨rfl, rfl⟩

end Belyi

/-! ## 4. Heights: `h(G(x)) ≤ |Θ| h(x) + c` and Lemma 3.1(a) -/

section Heights

variable {K : Type} [Field K] [NumberField K]

theorem finrank_pos_real : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos

theorem weilHeight_GΘ_le (Θ : Finset ℤ) (x : K) :
    genuineWeilHeight K (GΘ Θ x) ≤ (Θ.card : ℝ) * genuineWeilHeight K x +
      ∑ θ ∈ Θ, (genuineWeilHeight K (θ : K) + Real.log 2) := by
  have hd := finrank_pos_real (K := K)
  have h1 : genuineWeilHeight K (GΘ Θ x) ≤ ∑ θ ∈ Θ, genuineWeilHeight K (x - (θ : K)) := by
    unfold genuineWeilHeight GΘ
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le _ _) hd.le
  refine h1.trans ?_
  calc ∑ θ ∈ Θ, genuineWeilHeight K (x - (θ : K))
      ≤ ∑ θ ∈ Θ, (genuineWeilHeight K x + (genuineWeilHeight K (θ : K) + Real.log 2)) :=
        Finset.sum_le_sum fun θ _ => by linarith [weilHeight_sub_le x (θ : K)]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- A homogeneous binary form of degree five with prescribed dehomogenized coefficients. -/
noncomputable def homPoly (c : Fin 6 → K) : MvPolynomial (Fin 2) K :=
  ∑ i : Fin 6, MvPolynomial.C (c i) * MvPolynomial.X 0 ^ (i : ℕ) *
    MvPolynomial.X 1 ^ (5 - (i : ℕ))

omit [NumberField K] in
theorem homPoly_isHomogeneous (c : Fin 6 → K) : (homPoly c).IsHomogeneous 5 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (c i)).mul
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) (i : ℕ))).mul
    (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) (5 - (i : ℕ)))
  convert h using 1
  have := i.isLt
  omega

omit [NumberField K] in
theorem eval_homPoly (c : Fin 6 → K) (x : K) :
    MvPolynomial.eval ![x, 1] (homPoly c) = ∑ i : Fin 6, c i * x ^ (i : ℕ) := by
  simp [homPoly]

/-- The homogenized numerator `8 X₀ (X₀ + 21 X₁)^5`. -/
noncomputable def Ph : MvPolynomial (Fin 2) K :=
  MvPolynomial.C 8 * MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.C 21 * MvPolynomial.X 1) ^ 5

/-- The homogenized denominator `7 (X₀ + 7X₁)^3 (X₀ + 15X₁) (X₀ + 42X₁)^2`. -/
noncomputable def Qh : MvPolynomial (Fin 2) K :=
  MvPolynomial.C 7 * (MvPolynomial.X 0 + MvPolynomial.C 7 * MvPolynomial.X 1) ^ 3 *
    (MvPolynomial.X 0 + MvPolynomial.C 15 * MvPolynomial.X 1) *
    (MvPolynomial.X 0 + MvPolynomial.C 42 * MvPolynomial.X 1) ^ 2

/-- Explicit Bézout cofactors (computed with PARI/GP `gcdext`, checked by `ring` below):
`q₀₀ Ph + q₀₁ Qh = X₀¹¹` and `q₁₀ Ph + q₁₁ Qh = X₁¹¹`. -/
noncomputable def bezoutCoeff : Fin 2 × Fin 2 → Fin 6 → K
  | (0, 0) => ![-15009071175/512, -1858265955/128, -5447273895/2048, -444203865/2048,
      -15117585/2048, -164363/2048]
  | (0, 1) => ![0, 3859475445/256, 183784545/64, 26969355/128, 450765/64, 23517/256]
  | (1, 0) => ![310127/219561269760, 17609/25615481472, 9293323/77461215971328,
      1631545/180742837266432, 47113/180742837266432, 6773/2711142558996480]
  | (1, 1) => ![1/63530460, -1793/2439569664, -11593/89654185152, -32341/3765475776384,
      -10085/39537495652032, -6773/2372249739121920]

omit [NumberField K] in
theorem bezout_identity [CharZero K] (x : K) (k : Fin 2) :
    ∑ j, (homPoly (bezoutCoeff (k, j))).eval ![x, 1] * (![Ph, Qh] j).eval ![x, 1] =
      (![x, 1] k) ^ (5 + 6) := by
  fin_cases k <;>
  · simp only [eval_homPoly, Fin.sum_univ_succ, Fin.sum_univ_zero, bezoutCoeff,
      Ph, Qh]
    simp
    ring

/-- **Lemma 3.1(a).** `h(t(x)) ≥ 6 h(x) - c₁` on all of `K`. -/
theorem weilHeight_belyi_ge : ∃ c₁ : ℝ, ∀ x : K,
    6 * genuineWeilHeight K x - c₁ ≤ genuineWeilHeight K (belyi x) := by
  have hd := finrank_pos_real (K := K)
  obtain ⟨C, hC⟩ := Height.logHeight_eval_ge' (K := K) (ι := Fin 2) (ι' := Fin 2) (N := 6)
    (fun a => homPoly_isHomogeneous (bezoutCoeff a))
  refine ⟨-C / (Module.finrank ℚ K : ℝ), fun x => ?_⟩
  have h := hC ![Ph, Qh] (x := ![x, 1]) (bezout_identity x)
  have hp : (fun j => (![Ph, Qh] j).eval ![x, 1]) = ![Pb x, Qb x] := by
    funext j
    fin_cases j <;> simp [Ph, Qh, Pb, Qb]
  rw [hp, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_div_eq_logHeight] at h
  unfold genuineWeilHeight belyi
  rw [show 6 * (Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)) - -C / (Module.finrank ℚ K : ℝ) =
      (C + ((6 : ℕ) : ℝ) * Height.logHeight₁ x) / (Module.finrank ℚ K : ℝ) by push_cast; ring]
  exact div_le_div_of_nonneg_right h hd.le

end Heights

/-! ## 5. Proposition 3.2 and Theorem B's height bound -/

section Prop32

variable {K : Type} [Field K] [NumberField K]

/-- The parity count (3.2) for the Belyi map: `R_K(t(x)) ≤ c_S + h(G(x))/2 + log M_S(x)/(2d)`. -/
theorem radical_belyi_le (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, v.valuation K 2 = 1 ∧ v.valuation K 7 = 1) {x : K} (hG : GΘ Θ8 x ≠ 0) :
    radicalK (belyi x) ≤
      (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) / (Module.finrank ℚ K : ℝ) +
      (1 / 2) * genuineWeilHeight K (GΘ Θ8 x) +
      Real.log (genuineOddContactNorm K S (GΘ Θ8 x)) / (2 * (Module.finrank ℚ K : ℝ)) := by
  have hd := finrank_pos_real (K := K)
  have hL0 : ∀ v : HeightOneSpectrum (𝓞 K),
      0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) / (Module.finrank ℚ K : ℝ) :=
    fun v => div_nonneg (log_absNorm_pos v).le hd.le
  rw [radicalK_eq]
  have h := finsum_le_split
    (fun v : HeightOneSpectrum (𝓞 K) =>
      if v.valuation K (belyi x) = 1 ∧ v.valuation K (1 - belyi x) = 1 then 0
      else Real.log (Ideal.absNorm v.asIdeal : ℝ) / (Module.finrank ℚ K : ℝ))
    (fun v => Real.log (Ideal.absNorm v.asIdeal : ℝ) / (Module.finrank ℚ K : ℝ))
    (fun v => Real.log (Ideal.absNorm v.asIdeal : ℝ) / (Module.finrank ℚ K : ℝ))
    S (contactSet (GΘ Θ8 x)) ?_ ?_
  rotate_left
  · intro v
    split_ifs
    · exact le_rfl
    · exact hL0 v
  · intro v
    by_cases h1 : v.valuation K (belyi x) = 1 ∧ v.valuation K (1 - belyi x) = 1
    · rw [ite_eq_left h1]
      split_ifs <;> linarith [hL0 v]
    · rw [ite_eq_right h1]
      by_cases hvS : v ∈ S
      · rw [ite_eq_left hvS]
        split_ifs <;> linarith [hL0 v]
      · by_cases hvC : v ∈ contactSet (GΘ Θ8 x)
        · rw [ite_eq_left (⟨hvC, hvS⟩ : v ∈ contactSet (GΘ Θ8 x) ∧ v ∉ S), ite_eq_right hvS]
          linarith [hL0 v]
        · exfalso
          apply h1
          refine belyi_units v (hS v hvS).1 (hS v hvS).2 hG ?_
          rw [mem_contactSet hG] at hvC
          omega
  simp only [← Finset.sum_div] at h
  have hp := div_le_div_of_nonneg_right (parity_count S hG) hd.le
  refine h.trans ?_
  have e : ((1 / 2) * Height.logHeight₁ (GΘ Θ8 x) +
      (1 / 2) * Real.log (genuineOddContactNorm K S (GΘ Θ8 x))) / (Module.finrank ℚ K : ℝ) =
      (1 / 2) * genuineWeilHeight K (GΘ Θ8 x) +
      Real.log (genuineOddContactNorm K S (GΘ Θ8 x)) / (2 * (Module.finrank ℚ K : ℝ)) := by
    unfold genuineWeilHeight
    field_simp
  linarith

/-- If `h ≤ λ R_K + C` on `K \ {0,1}` then `λ ≥ 0` (since `R_K ≥ 0` and `h` is unbounded). -/
theorem lam_nonneg_of_bound (lam C : ℝ)
    (hyp : ∀ z : K, z ≠ 0 → z ≠ 1 → genuineWeilHeight K z ≤ lam * radicalK z + C) :
    0 ≤ lam := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Real.exp C < n := exists_nat_gt _
  have hz0 : (((n + 2 : ℕ) : ℤ) : K) ≠ 0 := by
    have : (((n + 2 : ℕ) : ℤ) : K) = ((n + 2 : ℕ) : K) := by push_cast; ring
    rw [this]; exact_mod_cast (show n + 2 ≠ 0 by omega)
  have hz1 : (((n + 2 : ℕ) : ℤ) : K) ≠ 1 := by
    have : (((n + 2 : ℕ) : ℤ) : K) = ((n + 2 : ℕ) : K) := by push_cast; ring
    rw [this]; exact_mod_cast (show n + 2 ≠ 1 by omega)
  have h := hyp _ hz0 hz1
  rw [weilHeight_intCast] at h
  have hR := radicalK_nonneg ((((n + 2 : ℕ) : ℤ) : K))
  have hneg' : lam * radicalK ((((n + 2 : ℕ) : ℤ) : K)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hneg.le hR
  have hm : max 1 ((n + 2 : ℕ) : ℤ).natAbs = n + 2 := by
    rw [Int.natAbs_natCast]; omega
  rw [hm] at h
  have hlog : C < Real.log ((n + 2 : ℕ) : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    push_cast; linarith
  linarith

/-- **Proposition 3.2.** If `h(z) ≤ λ R_K(z) + C` on `K \ {0, 1}` with `λ < 3/2`, then
`h(x) ≤ λ / (2d(6 - 4λ)) · log M_S(x) + C'` whenever `G(x) ≠ 0`, for every finite `S`
containing the primes above `2` and `7` (in particular the paper's `S`, above `2,3,5,7`). -/
theorem prop_3_2 (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, v.valuation K 2 = 1 ∧ v.valuation K 7 = 1) (lam C : ℝ) (hlam : lam < 3 / 2)
    (hyp : ∀ z : K, z ≠ 0 → z ≠ 1 → genuineWeilHeight K z ≤ lam * radicalK z + C) :
    ∃ C' : ℝ, ∀ x : K, GΘ Θ8 x ≠ 0 →
      genuineWeilHeight K x ≤
        lam / (2 * (Module.finrank ℚ K : ℝ) * (6 - 4 * lam)) *
          Real.log (genuineOddContactNorm K S (GΘ Θ8 x)) + C' := by
  have hd := finrank_pos_real (K := K)
  have hlam0 := lam_nonneg_of_bound lam C hyp
  obtain ⟨c₁, hc₁⟩ := weilHeight_belyi_ge (K := K)
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd_def
  set cS : ℝ := (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) / d
  set sig8 : ℝ := ∑ θ ∈ Θ8, (genuineWeilHeight K (θ : K) + Real.log 2)
  set c₂ : ℝ := cS + sig8 / 2
  have hpos : 0 < 6 - 4 * lam := by linarith
  refine ⟨(c₁ + lam * c₂ + C) / (6 - 4 * lam), fun x hG => ?_⟩
  set hx := genuineWeilHeight K x
  set lM := Real.log (genuineOddContactNorm K S (GΘ Θ8 x))
  have h1 := hc₁ x
  have h2 := hyp (belyi x) (belyi_ne_zero hG) (belyi_ne_one hG)
  have h3 := radical_belyi_le S hS hG
  have h4 := weilHeight_GΘ_le Θ8 x
  rw [card_Θ8] at h4
  have hR : radicalK (belyi x) ≤ 4 * hx + lM / (2 * d) + c₂ := by
    simp only [c₂]; push_cast at h4; linarith
  have hR' := mul_le_mul_of_nonneg_left hR hlam0
  have key : (6 - 4 * lam) * hx ≤ lam * lM / (2 * d) + (c₁ + lam * c₂ + C) := by
    have e1 : lam * (4 * hx + lM / (2 * d) + c₂) =
        4 * lam * hx + lam * lM / (2 * d) + lam * c₂ := by ring
    nlinarith
  have e2 : lam / (2 * d * (6 - 4 * lam)) * lM + (c₁ + lam * c₂ + C) / (6 - 4 * lam) =
      (lam * lM / (2 * d) + (c₁ + lam * c₂ + C)) / (6 - 4 * lam) := by
    field_simp
  rw [e2, le_div_iff₀ hpos]
  linarith

/-- **Theorem B's height bound (κ = 1).** `h(x) ≤ C₀ · M_S(x)` on `K \ Θ`. -/
theorem theoremB_height_bound (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, v.valuation K 2 = 1 ∧ v.valuation K 7 = 1) (lam C : ℝ) (hlam : lam < 3 / 2)
    (hyp : ∀ z : K, z ≠ 0 → z ≠ 1 → genuineWeilHeight K z ≤ lam * radicalK z + C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : K, GΘ Θ8 x ≠ 0 →
      genuineWeilHeight K x ≤ C₀ * genuineOddContactNorm K S (GΘ Θ8 x) := by
  have hd := finrank_pos_real (K := K)
  have hlam0 := lam_nonneg_of_bound lam C hyp
  obtain ⟨C', hC'⟩ := prop_3_2 S hS lam C hlam hyp
  set a : ℝ := lam / (2 * (Module.finrank ℚ K : ℝ) * (6 - 4 * lam))
  have ha : 0 ≤ a := div_nonneg hlam0 (by nlinarith)
  refine ⟨a + |C'| + 1, by positivity, fun x hG => ?_⟩
  set M := genuineOddContactNorm K S (GΘ Θ8 x)
  have hM1 : 1 ≤ M := one_le_oddNorm S _
  have hlog : Real.log M ≤ M := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h1 := hC' x hG
  have h2 : a * Real.log M ≤ a * M := mul_le_mul_of_nonneg_left hlog ha
  have h3 : C' ≤ |C'| * M := (le_abs_self C').trans (le_mul_of_one_le_right (abs_nonneg _) hM1)
  have e : (a + |C'| + 1) * M = a * M + |C'| * M + M := by ring
  linarith

/-- The exponent `e = max(1, ⌈dκ⌉)` of Theorem D is `1` for `κ = 1/d`. -/
theorem exponent_eq_one :
    max 1 ⌈(Module.finrank ℚ K : ℝ) * (1 / (Module.finrank ℚ K : ℝ))⌉ = 1 := by
  have hd := finrank_pos_real (K := K)
  rw [mul_one_div_cancel hd.ne', Int.ceil_one, max_self]

/-- **Order-one form (κ = 1/d, so `e = 1`).** Via `log y ≤ d · y^{1/d}`,
`h(x) ≤ C₀ · M_S(x)^{1/d}` on `K \ Θ`. -/
theorem theoremB_height_bound_order_one (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, v.valuation K 2 = 1 ∧ v.valuation K 7 = 1) (lam C : ℝ) (hlam : lam < 3 / 2)
    (hyp : ∀ z : K, z ≠ 0 → z ≠ 1 → genuineWeilHeight K z ≤ lam * radicalK z + C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : K, GΘ Θ8 x ≠ 0 →
      genuineWeilHeight K x ≤
        C₀ * genuineOddContactNorm K S (GΘ Θ8 x) ^ (1 / (Module.finrank ℚ K : ℝ)) := by
  have hd := finrank_pos_real (K := K)
  have hlam0 := lam_nonneg_of_bound lam C hyp
  obtain ⟨C', hC'⟩ := prop_3_2 S hS lam C hlam hyp
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  set a : ℝ := lam / (2 * d * (6 - 4 * lam))
  have ha : 0 ≤ a := div_nonneg hlam0 (by nlinarith)
  refine ⟨a * d + |C'| + 1, by positivity, fun x hG => ?_⟩
  set M := genuineOddContactNorm K S (GΘ Θ8 x)
  have hM1 : 1 ≤ M := one_le_oddNorm S _
  have hM0 : 0 < M := by linarith
  set R := M ^ (1 / d)
  have hR1 : 1 ≤ R := Real.one_le_rpow hM1 (by positivity)
  have hlogR : Real.log R = (1 / d) * Real.log M := Real.log_rpow hM0 _
  have hlR : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog : Real.log M ≤ d * R := by
    have : Real.log M = d * Real.log R := by
      rw [hlogR]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hlR hd.le
  have h1 := hC' x hG
  have h2 : a * Real.log M ≤ a * (d * R) := mul_le_mul_of_nonneg_left hlog ha
  have h3 : C' ≤ |C'| * R := (le_abs_self C').trans (le_mul_of_one_le_right (abs_nonneg _) hR1)
  have e : (a * d + |C'| + 1) * R = a * (d * R) + |C'| * R + R := by ring
  linarith

/-- The paper's `S`: the primes of `K` above `2, 3, 5, 7`, i.e. the zeros of `210`. -/
noncomputable def S210 : Finset (HeightOneSpectrum (𝓞 K)) := contactSet (210 : K)

theorem mul_eq_one_of_le_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : 1 ≤ a * b) : a = 1 ∧ b = 1 := by
  have hab : a * b ≤ a := by simpa using mul_le_mul' (le_refl a) hb
  have hab' : a * b ≤ b := by simpa using mul_le_mul' ha (le_refl b)
  exact ⟨le_antisymm ha (h.trans hab), le_antisymm hb (h.trans hab')⟩

theorem mul_le_one_aux {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1) :
    a * b ≤ 1 := by
  simpa using mul_le_mul' ha hb

theorem S210_spec (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ (S210 : Finset _)) :
    v.valuation K 2 = 1 ∧ v.valuation K 3 = 1 ∧ v.valuation K 5 = 1 ∧ v.valuation K 7 = 1 := by
  have h210 : (210 : K) ≠ 0 := by norm_num
  rw [S210, mem_contactSet h210] at hv
  have hge := one_le_valuation_of_ord_nonpos v h210 (by omega)
  have l2 : v.valuation K 2 ≤ 1 := by exact_mod_cast valuation_intCast_le_one v 2
  have l3 : v.valuation K 3 ≤ 1 := by exact_mod_cast valuation_intCast_le_one v 3
  have l5 : v.valuation K 5 ≤ 1 := by exact_mod_cast valuation_intCast_le_one v 5
  have l7 : v.valuation K 7 ≤ 1 := by exact_mod_cast valuation_intCast_le_one v 7
  rw [show (210 : K) = 2 * 3 * 5 * 7 by norm_num, map_mul, map_mul, map_mul] at hge
  obtain ⟨h235, h7⟩ := mul_eq_one_of_le_one (mul_le_one_aux (mul_le_one_aux l2 l3) l5) l7 hge
  obtain ⟨h23, h5⟩ := mul_eq_one_of_le_one (mul_le_one_aux l2 l3) l5 h235.ge
  obtain ⟨h2, h3⟩ := mul_eq_one_of_le_one l2 l3 h23.ge
  exact ⟨h2, h3, h5, h7⟩

/-- **Jaswal–Ryan §3 from `sharp_higher_abc`, over every number field.** With the paper's
`Θ` and `S` (primes above `2, 3, 5, 7`), `h(x) ≤ C₀ · M_S(x)^{1/d}` for `x ∈ K \ Θ`
(Theorem D(b) with `κ = 1/d`, `e = 1`), and also `h(x) ≤ C₁ · M_S(x)` (`κ = 1`). -/
theorem sec3_height_bound_of_sharpHigherABC (habc : SharpHigherABC) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : K, GΘ Θ8 x ≠ 0 →
      genuineWeilHeight K x ≤
        C₀ * genuineOddContactNorm K S210 (GΘ Θ8 x) ^ (1 / (Module.finrank ℚ K : ℝ))) ∧
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x : K, GΘ Θ8 x ≠ 0 →
      genuineWeilHeight K x ≤ C₁ * genuineOddContactNorm K S210 (GΘ Θ8 x)) := by
  obtain ⟨C, hC⟩ := abc_single_exponent (K := K) habc
  have hS : ∀ v ∉ (S210 : Finset (HeightOneSpectrum (𝓞 K))),
      v.valuation K 2 = 1 ∧ v.valuation K 7 = 1 :=
    fun v hv => ⟨(S210_spec v hv).1, (S210_spec v hv).2.2.2⟩
  exact ⟨theoremB_height_bound_order_one S210 hS (4 / 3) C (by norm_num) hC,
    theoremB_height_bound S210 hS (4 / 3) C (by norm_num) hC⟩

end Prop32

/-! ## 6. Direct truncated Vojta on `ℙ¹` with `m` rational marks (no Belyi map) -/

section Vojta

variable {K : Type} [Field K] [NumberField K]

/-- Truncated (at one) counting function of the mark `θ`:
`N^{(1)}_θ(x) = (1/d) Σ_{v : v(x - θ) > 0} log N v`. -/
noncomputable def truncCount (θ : ℤ) (x : K) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 K),
    if 0 < ord v (x - (θ : K)) then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) /
    (Module.finrank ℚ K : ℝ)

/-- `N^{(1)}_D(x)` for the divisor `D = Σ_{θ ∈ Θ} [θ]` on `ℙ¹`. -/
noncomputable def truncCountD (Θ : Finset ℤ) (x : K) : ℝ := ∑ θ ∈ Θ, truncCount θ x

/-- Truncated Vojta for `(ℙ¹, D = Σ_{θ ∈ Θ} [θ])` over `K` with exponent `ε`:
`h_{K_{ℙ¹}+D} = (m - 2) h`, so `(m - 2 - ε) h(x) ≤ N^{(1)}_D(x) + C` off `D`. This is the
`ℙ¹`, `m`-marked instance of the truncated Vojta height inequality. -/
def TruncatedVojtaP1 (K : Type) [Field K] [NumberField K] (Θ : Finset ℤ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : K, GΘ Θ x ≠ 0 →
    ((Θ.card : ℝ) - 2 - ε) * genuineWeilHeight K x ≤ truncCountD Θ x + C

open Classical in
/-- The local count: off `S` (where the marks are pairwise incongruent) at most one mark meets
`x`, and then `G_Θ(x)` vanishes there. -/
theorem local_mark_count (Θ : Finset ℤ) (v : HeightOneSpectrum (𝓞 K))
    (hv : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ ≠ θ' → v.valuation K ((θ - θ' : ℤ) : K) = 1)
    {x : K} (hG : GΘ Θ x ≠ 0) :
    ∑ θ ∈ Θ, (if 0 < ord v (x - (θ : K)) then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      if v ∈ contactSet (GΘ Θ x) then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0 := by
  classical
  have hL := (log_absNorm_pos v).le
  have hxθ : ∀ θ ∈ Θ, x - (θ : K) ≠ 0 := fun θ hθ => (Finset.prod_ne_zero_iff.1 hG) θ hθ
  by_cases hex : ∃ θ₀ ∈ Θ, 0 < ord v (x - (θ₀ : K))
  · obtain ⟨θ₀, hθ₀, hpos⟩ := hex
    have hlt : v.valuation K (x - (θ₀ : K)) < 1 := (ord_pos_iff v (hxθ θ₀ hθ₀)).1 hpos
    have hother : ∀ θ ∈ Θ, θ ≠ θ₀ → v.valuation K (x - (θ : K)) = 1 := by
      intro θ hθ hne
      have e : x - (θ : K) = (x - (θ₀ : K)) + ((θ₀ - θ : ℤ) : K) := by push_cast; ring
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hv θ₀ hθ₀ θ hθ hne.symm]; exact hlt)]
      exact hv θ₀ hθ₀ θ hθ hne.symm
    rw [Finset.sum_eq_single θ₀]
    · rw [ite_eq_left hpos]
      have hGlt : v.valuation K (GΘ Θ x) < 1 := by
        rw [GΘ, map_prod, ← Finset.mul_prod_erase Θ _ hθ₀,
          Finset.prod_eq_one (fun θ hθ => hother θ (Finset.mem_of_mem_erase hθ)
            (Finset.ne_of_mem_erase hθ)), mul_one]
        exact hlt
      rw [ite_eq_left ((mem_contactSet hG v).2 ((ord_pos_iff v hG).2 hGlt))]
    · intro θ hθ hne
      have h1 := hother θ hθ hne
      have : ¬ 0 < ord v (x - (θ : K)) := by
        rw [ord_pos_iff v (hxθ θ hθ), h1]; exact lt_irrefl 1
      exact ite_eq_right this
    · intro h; exact absurd hθ₀ h
  · simp only [not_exists, not_and, not_lt] at hex
    rw [Finset.sum_eq_zero fun θ hθ => ite_eq_right (not_lt.2 (hex θ hθ))]
    split_ifs
    · exact hL
    · exact le_rfl

/-- `N^{(1)}_D(x) ≤ c_S + h(G(x))/2 + log M_S(x) / (2d)`. -/
theorem truncCountD_le (Θ : Finset ℤ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ ≠ θ' → v.valuation K ((θ - θ' : ℤ) : K) = 1)
    {x : K} (hG : GΘ Θ x ≠ 0) :
    truncCountD Θ x ≤
      (Θ.card : ℝ) * (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) /
        (Module.finrank ℚ K : ℝ) +
      (1 / 2) * genuineWeilHeight K (GΘ Θ x) +
      Real.log (genuineOddContactNorm K S (GΘ Θ x)) / (2 * (Module.finrank ℚ K : ℝ)) := by
  classical
  have hd := finrank_pos_real (K := K)
  have hxθ : ∀ θ ∈ Θ, x - (θ : K) ≠ 0 := fun θ hθ => (Finset.prod_ne_zero_iff.1 hG) θ hθ
  set L : HeightOneSpectrum (𝓞 K) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal : ℝ)
  have hL0 : ∀ v, 0 ≤ L v := fun v => (log_absNorm_pos v).le
  have hswap : ∑ θ ∈ Θ, (∑ᶠ v : HeightOneSpectrum (𝓞 K),
      if 0 < ord v (x - (θ : K)) then L v else 0) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ θ ∈ Θ, (if 0 < ord v (x - (θ : K)) then L v else 0) := by
    refine (finsum_sum_comm Θ (fun v θ => if 0 < ord v (x - (θ : K)) then L v else 0) ?_).symm
    intro θ hθ
    refine (finite_contact (hxθ θ hθ)).subset ?_
    intro v hv
    by_contra h
    exact hv (ite_eq_right h)
  have h := finsum_le_split
    (fun v => ∑ θ ∈ Θ, (if 0 < ord v (x - (θ : K)) then L v else 0))
    (fun v => (Θ.card : ℝ) * L v) L S (contactSet (GΘ Θ x)) ?_ ?_
  rotate_left
  · intro v
    exact Finset.sum_nonneg fun θ _ => by split_ifs; exacts [hL0 v, le_rfl]
  · intro v
    by_cases hvS : v ∈ S
    · rw [ite_eq_left hvS, ite_eq_right (fun h => h.2 hvS)]
      have : ∑ θ ∈ Θ, (if 0 < ord v (x - (θ : K)) then L v else 0) ≤ ∑ _θ ∈ Θ, L v :=
        Finset.sum_le_sum fun θ _ => by split_ifs; exacts [le_rfl, hL0 v]
      rw [Finset.sum_const, nsmul_eq_mul] at this
      linarith
    · rw [ite_eq_right hvS, zero_add]
      refine (local_mark_count Θ v (hS v hvS) hG).trans ?_
      by_cases hvC : v ∈ contactSet (GΘ Θ x)
      · rw [ite_eq_left hvC, ite_eq_left ⟨hvC, hvS⟩]
      · rw [ite_eq_right hvC, ite_eq_right (fun h => hvC h.1)]
  have hp := parity_count S hG
  unfold truncCountD truncCount
  rw [← Finset.sum_div, hswap]
  have e1 : ∑ v ∈ S, (Θ.card : ℝ) * L v = (Θ.card : ℝ) * ∑ v ∈ S, L v := by
    rw [Finset.mul_sum]
  rw [e1] at h
  have h' := div_le_div_of_nonneg_right h hd.le
  refine h'.trans ?_
  have hp' := div_le_div_of_nonneg_right hp hd.le
  unfold genuineWeilHeight
  rw [add_div]
  have e2 : ((1 / 2) * Height.logHeight₁ (GΘ Θ x) +
      (1 / 2) * Real.log (genuineOddContactNorm K S (GΘ Θ x))) / (Module.finrank ℚ K : ℝ) =
      (1 / 2) * (Height.logHeight₁ (GΘ Θ x) / (Module.finrank ℚ K : ℝ)) +
      Real.log (genuineOddContactNorm K S (GΘ Θ x)) / (2 * (Module.finrank ℚ K : ℝ)) := by
    field_simp
  linarith

/-- **Direct `m`-mark Vojta specialization.** Truncated Vojta for `(ℙ¹, Σ_{θ∈Θ} [θ])` with
`m = |Θ|` and `ε < m/2 - 2` gives `h(x) ≤ log M_S(x) / (2d(m/2 - 2 - ε)) + C'` off `Θ`,
for any finite `S` off which the marks are pairwise incongruent. -/
theorem direct_vojta_height_bound (Θ : Finset ℤ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ ≠ θ' → v.valuation K ((θ - θ' : ℤ) : K) = 1)
    (ε : ℝ) (hε : 0 < (Θ.card : ℝ) / 2 - 2 - ε) (hV : TruncatedVojtaP1 K Θ ε) :
    ∃ C' : ℝ, ∀ x : K, GΘ Θ x ≠ 0 →
      genuineWeilHeight K x ≤
        Real.log (genuineOddContactNorm K S (GΘ Θ x)) /
          (2 * (Module.finrank ℚ K : ℝ) * ((Θ.card : ℝ) / 2 - 2 - ε)) + C' := by
  have hd := finrank_pos_real (K := K)
  obtain ⟨C, hC⟩ := hV
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  set m : ℝ := (Θ.card : ℝ)
  set cS : ℝ := m * (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) / d
  set sig : ℝ := ∑ θ ∈ Θ, (genuineWeilHeight K (θ : K) + Real.log 2)
  set κ : ℝ := m / 2 - 2 - ε
  refine ⟨(cS + sig / 2 + C) / κ, fun x hG => ?_⟩
  set hx := genuineWeilHeight K x
  set lM := Real.log (genuineOddContactNorm K S (GΘ Θ x))
  have h1 := hC x hG
  have h2 := truncCountD_le Θ S hS hG
  have h3 := weilHeight_GΘ_le Θ x
  have key : κ * hx ≤ lM / (2 * d) + (cS + sig / 2 + C) := by
    simp only [κ]; nlinarith
  have e : lM / (2 * d * κ) + (cS + sig / 2 + C) / κ = (lM / (2 * d) + (cS + sig / 2 + C)) / κ := by
    field_simp
  rw [e, le_div_iff₀ hε]
  linarith

/-- `log y ≤ d · y^{1/d}` turns a logarithmic height bound into an order-one power bound. -/
theorem le_rpow_of_le_log {d a C' u M : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hM1 : 1 ≤ M)
    (h : u ≤ a * Real.log M + C') : u ≤ (a * d + |C'| + 1) * M ^ (1 / d) := by
  have hM0 : 0 < M := by linarith
  set R := M ^ (1 / d)
  have hR1 : 1 ≤ R := Real.one_le_rpow hM1 (by positivity)
  have hlogR : Real.log R = (1 / d) * Real.log M := Real.log_rpow hM0 _
  have hlR : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog : Real.log M ≤ d * R := by
    have : Real.log M = d * Real.log R := by
      rw [hlogR]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hlR hd.le
  have h2 : a * Real.log M ≤ a * (d * R) := mul_le_mul_of_nonneg_left hlog ha
  have h3 : C' ≤ |C'| * R := (le_abs_self C').trans (le_mul_of_one_le_right (abs_nonneg _) hR1)
  have e : (a * d + |C'| + 1) * R = a * (d * R) + |C'| * R + R := by ring
  linarith

/-- Every integer dividing `210³` is a unit off the primes above `2, 3, 5, 7`. -/
theorem valuation_eq_one_of_dvd (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ (S210 : Finset _))
    {n : ℤ} (hn : n ∣ 210 ^ 3) : v.valuation K (n : K) = 1 := by
  obtain ⟨k, hk⟩ := hn
  obtain ⟨h2, h3, h5, h7⟩ := S210_spec v hv
  have h210 : v.valuation K ((210 ^ 3 : ℤ) : K) = 1 := by
    rw [show ((210 ^ 3 : ℤ) : K) = (2 * 3 * 5 * 7) ^ 3 by push_cast; ring]
    simp only [map_pow, map_mul, h2, h3, h5, h7, mul_one, one_pow]
  rw [hk, Int.cast_mul, map_mul] at h210
  exact (mul_eq_one_of_le_one (valuation_intCast_le_one v n) (valuation_intCast_le_one v k)
    h210.ge).1

theorem Θ8_diff_dvd : ∀ θ ∈ Θ8, ∀ θ' ∈ Θ8, θ ≠ θ' → (θ - θ') ∣ (210 : ℤ) ^ 3 := by
  decide

/-- **Direct 8-mark Vojta specialization (bypassing the Belyi map).** Truncated Vojta for
`(ℙ¹, Σ_{θ ∈ Θ} [θ])` with the paper's eight marks and any `ε < 2` gives, with the paper's
`S`, both `h(x) ≤ log M_S(x)/(2d(2 - ε)) + C'` and the order-one bound
`h(x) ≤ C₀ · M_S(x)^{1/d}` on `K \ Θ`. -/
theorem direct_vojta_8mark (ε : ℝ) (hε : ε < 2) (hV : TruncatedVojtaP1 K Θ8 ε) :
    (∃ C' : ℝ, ∀ x : K, GΘ Θ8 x ≠ 0 →
      genuineWeilHeight K x ≤
        Real.log (genuineOddContactNorm K S210 (GΘ Θ8 x)) /
          (2 * (Module.finrank ℚ K : ℝ) * (2 - ε)) + C') ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : K, GΘ Θ8 x ≠ 0 →
      genuineWeilHeight K x ≤
        C₀ * genuineOddContactNorm K S210 (GΘ Θ8 x) ^ (1 / (Module.finrank ℚ K : ℝ))) := by
  have hd := finrank_pos_real (K := K)
  have hS : ∀ v ∉ (S210 : Finset (HeightOneSpectrum (𝓞 K))), ∀ θ ∈ Θ8, ∀ θ' ∈ Θ8, θ ≠ θ' →
      v.valuation K ((θ - θ' : ℤ) : K) = 1 :=
    fun v hv θ hθ θ' hθ' hne => valuation_eq_one_of_dvd v hv (Θ8_diff_dvd θ hθ θ' hθ' hne)
  have hm : (Θ8.card : ℝ) / 2 - 2 - ε = 2 - ε := by rw [card_Θ8]; norm_num
  obtain ⟨C', hC'⟩ := direct_vojta_height_bound Θ8 S210 hS ε (by rw [hm]; linarith) hV
  rw [hm] at hC'
  refine ⟨⟨C', hC'⟩, ?_⟩
  set a : ℝ := 1 / (2 * (Module.finrank ℚ K : ℝ) * (2 - ε))
  have ha : 0 ≤ a := div_nonneg zero_le_one (by nlinarith)
  refine ⟨a * (Module.finrank ℚ K : ℝ) + |C'| + 1, by positivity, fun x hG => ?_⟩
  refine le_rpow_of_le_log hd ha (one_le_oddNorm S210 _) ?_
  have := hC' x hG
  rw [div_eq_mul_one_div, mul_comm] at this
  exact this

end Vojta

end TotallyRealH10.AllFields_Sec3_ABCOddContact
