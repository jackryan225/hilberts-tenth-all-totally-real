import TotallyRealH10.External
import TotallyRealH10.FieldCoordinateEquations
import TotallyRealH10.Sec6_EllipticDiophantine
import TotallyRealH10.Sec4_TubeArithmetic
import TotallyRealH10.Sec5_BBGateCertificate
import TotallyRealH10.Sec5_CommonShiftCompleteness
import TotallyRealH10.Sec5_GatedNormSoundness
import TotallyRealH10.Sec5_GateNormAssembly
import TotallyRealH10.Sec5_MahlerLiftGenuine

/-!
# Wave 3: §4–§5 integration from `External.ExternalInputs`

Over genuine Mathlib number fields `K` (`[NumberField K] [NumberField.IsTotallyReal K]`):

* `daans_semilocal_isDiophantine`: Daans's `T(Q, Q')` is `IsDiophantine` (Lemma 5.2).
* `fourSquareCondition_isDiophantine`, `tube_isDiophantine(_neg_one)`, `tube_contains_rat`,
  `tube_point_totally_positive`: the §4 tube.
* `prop_4_1_from_external` (Jaswal 3.1 + 1.6, resp. 10.3 + 10.2, through
  `Sec4_TubeArithmetic.height_pullback`) and `prop_4_1_tube`, which uses the one named
  local hypothesis `NegOneQuaternionRamified`.
* `prop_5_4_from_external`: Green–Tao + Bhargava–Burungale + `common_rational_shift` +
  `BBGateSetup.gated_test_of_gate_setup`.
* `gatedTest_isDiophantineOn`, `gated_test_isDiophantine`: the gated determinant-norm test is
  Diophantine in coordinates of `K ⊗_ℚ F ≅ K^{[F:ℚ]}`.

No `sorry`, no custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace TotallyRealH10.Wave3_TubeAndGate

open MvPolynomial
open scoped TensorProduct
open TotallyRealH10.FieldCoordinateEquations
open TotallyRealH10.Sec6_EllipticDiophantine

/-! ## 0. From `IsDiophantineOn` on one coordinate to `IsDiophantine` -/

section Bridge

variable {K : Type} [Field K]

theorem isDiophantine_of_on {P : K → Prop}
    (h : IsDiophantineOn (fun x : Unit → K => P (x ()))) : IsDiophantine P := by
  obtain ⟨m, k, sys, hs⟩ := h
  let f : Unit ⊕ Fin m → Fin (m + 1) := Sum.elim (fun _ => 0) Fin.succ
  refine ⟨m, k, fun j => rename f (sys j), fun x => (hs fun _ => x).trans ?_⟩
  have hf (y : Fin m → K) : (Fin.cons x y : Fin (m + 1) → K) ∘ f = Sum.elim (fun _ => x) y := by
    funext i; cases i <;> rfl
  simp only [eval_rename, hf]

theorem isDiophantineOn_of_isDiophantine {P : K → Prop} (h : IsDiophantine P) :
    IsDiophantineOn (fun x : Unit → K => P (x ())) := by
  obtain ⟨m, k, sys, hs⟩ := h
  let f : Fin (m + 1) → Unit ⊕ Fin m := Fin.cons (Sum.inl ()) Sum.inr
  refine ⟨m, k, fun j => rename f (sys j), fun x => (hs (x ())).trans ?_⟩
  have hf (y : Fin m → K) : Sum.elim x y ∘ f = (Fin.cons (x ()) y : Fin (m + 1) → K) := by
    funext i; refine Fin.cases rfl (fun j => rfl) i
  simp only [eval_rename, hf]

end Bridge


/-! ## 1. Daans: the semilocal ring `T(Q, Q')` is Diophantine -/

section Daans

open External

variable {K : Type} [Field K] [NumberField K]

/-- `DaansSFormula` written out: the `∃₃` formula is Diophantine in the trace variable. -/
theorem daansSFormula_isDiophantineOn (a b : K) :
    IsDiophantineOn (fun x : Unit → K => DaansSFormula a b (x ())) := by
  unfold DaansSFormula DaansNrd
  dioph

/-- **Daans, Lemma 5.2 ⇒ `T(Q, Q')` is Diophantine.** For nonreal `[a, b)_K`, `[a', b')_K`
with `(1 + 4a)b(1 + 4a')b' ≠ 0`, the semilocal ring `T` is Diophantine over `K`, with an
explicit seven-witness system read off `DaansSFormula`. -/
theorem daans_semilocal_isDiophantine (h52 : Daans_Lemma_5_2) (a b a' b' : K)
    (hab : (1 + 4 * a) * b ≠ 0) (hab' : (1 + 4 * a') * b' ≠ 0)
    (hQ : DaansNonreal a b) (hQ' : DaansNonreal a' b') :
    IsDiophantine (DaansT a b a' b') := by
  apply isDiophantine_of_on
  refine IsDiophantineOn.congr (P := fun x : Unit → K =>
    ∃ y : K, DaansSFormula a b y ∧ DaansSFormula a' b' (x () - y)) ?_
    (fun x => (h52 K a b a' b' hab hab' hQ hQ' (x ())).symm)
  unfold DaansSFormula DaansNrd
  dioph

end Daans


/-! ## 2. The four-square condition and the Daans tube -/

section Tube

open External Sec4_TubeArithmetic

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- Tube condition (2) is Diophantine: `∃ a b c d, ξ - 2Q = a² + b² + c² + d² ∧ ξ - 2Q ≠ 0`. -/
theorem fourSquareCondition_isDiophantine (Q : ℚ) :
    IsDiophantine (fun ξ : K => FourSquareCondition Q ξ) := by
  apply isDiophantine_of_on
  unfold FourSquareCondition
  dioph

/-- The genuine §4 tube attached to two quaternion algebras `[a, b)_K`, `[a', b')_K`:
`ξ ≠ 0`, condition (2), and condition (1) in Daans's form `ξ⁻¹ ∈ T([a, b)_K, [a', b')_K)`. -/
def DaansTube (Q : ℚ) (a b a' b' : K) (ξ : K) : Prop :=
  ξ ≠ 0 ∧ FourSquareCondition Q ξ ∧ DaansT a b a' b' ξ⁻¹

theorem daansTube_iff (Q : ℚ) (a b a' b' ξ : K) :
    DaansTube Q a b a' b' ξ ↔ ∃ u : K, (ξ * u = 1 ∧ FourSquareCondition Q ξ) ∧ DaansT a b a' b' u := by
  constructor
  · rintro ⟨h0, h2, h1⟩
    exact ⟨ξ⁻¹, ⟨mul_inv_cancel₀ h0, h2⟩, h1⟩
  · rintro ⟨u, ⟨hu, h2⟩, h1⟩
    have h0 : ξ ≠ 0 := by rintro rfl; simp at hu
    have : u = ξ⁻¹ := eq_inv_of_mul_eq_one_right hu
    exact ⟨h0, h2, this ▸ h1⟩

/-- **The tube is Diophantine** (Daans, Lemma 5.2, plus Lagrange-type condition (2)). -/
theorem tube_isDiophantine (h52 : Daans_Lemma_5_2) (Q : ℚ) (a b a' b' : K)
    (hab : (1 + 4 * a) * b ≠ 0) (hab' : (1 + 4 * a') * b' ≠ 0)
    (hQ : DaansNonreal a b) (hQ' : DaansNonreal a' b') :
    IsDiophantine (DaansTube Q a b a' b') := by
  have hT := isDiophantineOn_of_isDiophantine
    (daans_semilocal_isDiophantine h52 a b a' b' hab hab' hQ hQ')
  apply isDiophantine_of_on
  refine IsDiophantineOn.congr (P := fun x : Unit → K =>
    ∃ u : K, (x () * u = 1 ∧ FourSquareCondition Q (x ())) ∧ DaansT a b a' b' u) ?_
    (fun x => (daansTube_iff Q a b a' b' (x ())).symm)
  apply dio_exists
  beta_reduce
  refine IsDiophantineOn.and ?_ (hT.reindex (fun _ => Sum.inr ()))
  unfold FourSquareCondition
  dioph

/-- `w.valuation x ≤ 1 ↔ 0 ≤ v_w(x)` for the additive valuation of `Sec4_TubeArithmetic`. -/
theorem valuation_le_one_iff_vw_nonneg (w : External.Place K) {x : K} (hx : x ≠ 0) :
    w.valuation K x ≤ 1 ↔ 0 ≤ vw K w x := by
  rw [valuation_eq_vw w hx, ← WithZero.coe_one, WithZero.coe_le_coe, ← ofAdd_zero,
    Multiplicative.ofAdd_le]
  omega

/-- **Rational completeness of the Daans tube.** If every common ramified place lies above a
prime of `P`, then each rational `r > 2Q ≥ 0` with `1/r ∈ ℤ_(p)` for all `p ∈ P` lies in the
tube (condition (2) with rational four-square witnesses by
`Sec4_TubeArithmetic.fourSquareCondition_of_rat_gt`). -/
theorem tube_contains_rat {Q : ℚ} (hQ : 0 ≤ Q) (a b a' b' : K) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hram : ∀ w : External.Place K, DaansRamified a b w → DaansRamified a' b' w → ∃ p ∈ P, LiesAbove w p)
    {r : ℚ} (hr : 2 * Q < r) (hint : ∀ p ∈ P, ¬ p ∣ (r⁻¹).den) :
    DaansTube Q a b a' b' (r : K) ∧
      ∃ x₁ x₂ x₃ x₄ : ℚ, (r : K) - 2 * (Q : K) =
        (x₁ : K) ^ 2 + (x₂ : K) ^ 2 + (x₃ : K) ^ 2 + (x₄ : K) ^ 2 := by
  have hr0 : r ≠ 0 := by intro h; rw [h] at hr; linarith
  have hrK : (r : K) ≠ 0 := by exact_mod_cast hr0
  obtain ⟨x₁, x₂, x₃, x₄, h1, h2⟩ := fourSquareCondition_of_rat_gt (K := K) hr
  refine ⟨⟨hrK, ⟨_, _, _, _, h1, h2⟩, fun w h h' => ?_⟩, x₁, x₂, x₃, x₄, h1⟩
  obtain ⟨p, hpP, hpw⟩ := hram w h h'
  rw [valuation_le_one_iff_vw_nonneg w (inv_ne_zero hrK)]
  have := vw_ratCast_nonneg (K := K) w (hP p hpP) hpw (hint p hpP)
  simpa using this

/-- **Tube points are totally positive** after the Möbius pullback `z = 1 + Q/ξ`:
`z ∈ (1, 3/2)` and `g_q(z) > 0` at every real place. -/
theorem tube_point_totally_positive {Q : ℚ} (hQ : 0 < Q) {q : ℚ} (hq : 3 ≤ q)
    {a b a' b' ξ : K} (h : DaansTube Q a b a' b' ξ) (v : NumberField.InfinitePlace K) :
    1 < realEmb v (1 + (Q : K) / ξ) ∧ realEmb v (1 + (Q : K) / ξ) < 3 / 2 ∧
      0 < realEmb v (gq (q : K) (1 + (Q : K) / ξ)) :=
  Sec4_TubeArithmetic.tube_point_totally_positive hQ hq h.2.1 v

/-- The algebra `(-1, b)_K ≅ [-1/2, b)_K` with `b ∈ ℚ_{>0}` is nonreal (split at every real
place, since `x² + xy + y²/2` represents every positive real) and nondegenerate. -/
theorem neg_one_quaternion_nonreal {b : ℚ} (hb : 0 < b) :
    DaansNonreal (-1 / 2 : K) (b : K) ∧ (1 + 4 * (-1 / 2 : K)) * (b : K) ≠ 0 := by
  refine ⟨fun φ => ⟨Real.sqrt b, 0, ?_⟩, ?_⟩
  · rw [map_ratCast]
    simp [Real.sq_sqrt (show (0 : ℝ) ≤ b by exact_mod_cast hb.le)]
  · have : (b : K) ≠ 0 := by exact_mod_cast hb.ne'
    intro h
    apply this
    linear_combination -h

/-- **The tube for `(-1, b)_K`, `(-1, b')_K` with rational `b, b' > 0` is Diophantine**, all
side conditions of Daans's Lemma 5.2 being discharged (this covers `b ∈ {3q, 11q, qq'}`). -/
theorem tube_isDiophantine_neg_one (h52 : Daans_Lemma_5_2) (Q : ℚ) {b b' : ℚ}
    (hb : 0 < b) (hb' : 0 < b') :
    IsDiophantine (DaansTube Q (-1 / 2 : K) (b : K) (-1 / 2) (b' : K)) :=
  tube_isDiophantine h52 Q _ _ _ _ (neg_one_quaternion_nonreal hb).2
    (neg_one_quaternion_nonreal hb').2 (neg_one_quaternion_nonreal hb).1
    (neg_one_quaternion_nonreal hb').1

end Tube


/-! ## 3. Proposition 5.4: common rational shift and BB completeness -/

section Prop54

open External Sec5_CommonShiftCompleteness Sec5_BBGateCertificate

/-- The published converse of Bhargava–Burungale's Lemma 2.2 is exactly the hypothesis
`BB22Hypothesis` of `Sec5_BBGateCertificate`. -/
theorem bb22_of_external (h : BB_Lemma_2_2_converse) : BB22Hypothesis := by
  intro c hc
  obtain ⟨m, hm, h7, r, hr, hcm⟩ := hc.squarefree_part
  exact h c hc.isSquare_den hc.pos hc.lt_one hc.two_adic_val ⟨m, hm, h7, r, hr, hcm⟩

/-- Green–Tao supplies the progression of length `J₀ + H₀ + 1` inside `P`. -/
theorem greenTao_progression (h : GreenTao_1_2) (S : CommonShiftSetup) :
    ∃ b δ : ℕ, 0 < δ ∧ ∀ j : ℕ, j ≤ S.J0 + S.H0 → b + δ * j ∈ S.P := by
  obtain ⟨a, d, hd, hj⟩ := greenTao_exists h S.P S.P_density (S.J0 + S.H0 + 1)
  exact ⟨a, d, hd, fun j hj' => by rw [mul_comm]; exact hj j (Nat.lt_succ_of_le hj')⟩

/-- **Proposition 5.4 from the external inputs.** Green–Tao gives one rational shift `ξ₀`
such that for every offset `α ∈ H`: `ξ₀ + α` is in the rational tube; the eight numbers
`ℓ_{α,θ}` (`θ ∈ Θ`) are pairwise distinct primes of `P` exceeding `D₀` and `δ` with
`ξ₀ + α - θ = ℓ_{α,θ}/(D₀δ)`; and, for `D := 14 ∏_θ (ξ₀ + α - θ)` and every rational
`u ≠ 0` that is an `ℓ_{α,θ}`-unit for all `θ` (the norm `u = N(1 - Z)` of the paper),
Bhargava–Burungale's equation `Φ(c)`, `c = 2D/(D + u²)²`, has rational witnesses. -/
theorem prop_5_4_from_external (X : ExternalInputs) (S : CommonShiftSetup)
    (hP8 : ∀ p ∈ S.P, p % 8 = 1) :
    ∃ b δ : ℕ, 0 < b ∧ 0 < δ ∧ ∃ ξ0 : ℚ, ∀ α ∈ S.H,
      RationalTube S.Q (ξ0 + α) ∧
      (∀ θ ∈ S.Theta,
        Nat.Prime (b + δ * S.index α θ) ∧ (b + δ * S.index α θ) ∈ S.P ∧
        S.D0 < b + δ * S.index α θ ∧ δ < b + δ * S.index α θ ∧
        ξ0 + α - θ = ((b + δ * S.index α θ : ℕ) : ℚ) / ((S.D0 : ℚ) * (δ : ℚ))) ∧
      (∀ θ₁ ∈ S.Theta, ∀ θ₂ ∈ S.Theta, θ₁ ≠ θ₂ →
        b + δ * S.index α θ₁ ≠ b + δ * S.index α θ₂) ∧
      14 < 14 * ∏ θ ∈ S.Theta, (ξ0 + α - θ) ∧
      ∀ u : ℚ, u ≠ 0 → (∀ θ ∈ S.Theta, padicValRat (b + δ * S.index α θ) u = 0) →
        let D := 14 * ∏ θ ∈ S.Theta, (ξ0 + α - θ)
        let c := 2 * D / (D + u ^ 2) ^ 2
        ∃ s t z : ℚ, BBEquation c s t z := by
  obtain ⟨b, δ, hδ, hAP⟩ := greenTao_progression X.published.greenTao S
  obtain ⟨hb, ξ0, hξ0⟩ := common_rational_shift S b δ hδ hAP
    (fun x hx => (rationalTube_of_arithmetic S.Q x hx).2)
  refine ⟨b, δ, hb, hδ, ξ0, fun α hα => ?_⟩
  obtain ⟨htube, hθ, hdist⟩ := hξ0 α hα
  -- the eight primes, as a `Finset ℕ`
  set ℓ : ℚ → ℕ := fun θ => b + δ * S.index α θ with hℓ
  have hinj : Set.InjOn ℓ S.Theta := fun θ₁ h₁ θ₂ h₂ he => by
    by_contra hne; exact hdist θ₁ h₁ θ₂ h₂ hne he
  set L0 : ℕ := S.D0 * δ with hL0
  have hL0pos : 0 < L0 := Nat.mul_pos S.D0_pos hδ
  have hL0Q : (0 : ℚ) < (L0 : ℚ) := by exact_mod_cast hL0pos
  -- each factor exceeds `L0`
  have hbig : ∀ θ ∈ S.Theta, L0 < ℓ θ := by
    intro θ hθm
    have hlow := S.index_lower α hα θ hθm
    have h1 : S.D0 < S.index α θ := by
      have : S.D0 * 1 < S.D0 * (2 * S.Q + 2) :=
        Nat.mul_lt_mul_of_pos_left (by omega) S.D0_pos
      omega
    have : δ * S.D0 < δ * S.index α θ := Nat.mul_lt_mul_of_pos_left h1 hδ
    simp only [hℓ, hL0]
    nlinarith
  have hprod : ∏ θ ∈ S.Theta, (ξ0 + α - θ) =
      ((∏ θ ∈ S.Theta, ℓ θ : ℕ) : ℚ) / (L0 : ℚ) ^ 8 := by
    rw [← S.Theta_card, Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun θ hθm => ?_
    rw [(hθ θ hθm).2.2.2.2]
    simp [hℓ, hL0]
  have hprodlt : L0 ^ 8 < ∏ θ ∈ S.Theta, ℓ θ := by
    have hne : S.Theta.Nonempty := ⟨0, S.zero_mem_Theta⟩
    calc L0 ^ 8 = ∏ _θ ∈ S.Theta, L0 := by rw [Finset.prod_const, S.Theta_card]
      _ < ∏ θ ∈ S.Theta, ℓ θ := Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => hL0pos) hbig hne
  have hD14 : 14 < 14 * ∏ θ ∈ S.Theta, (ξ0 + α - θ) := by
    rw [hprod]
    have : ((L0 : ℚ)) ^ 8 < ((∏ θ ∈ S.Theta, ℓ θ : ℕ) : ℚ) := by exact_mod_cast hprodlt
    have h8 : (0 : ℚ) < (L0 : ℚ) ^ 8 := by positivity
    rw [mul_div_assoc']
    rw [lt_div_iff₀ h8]
    nlinarith
  refine ⟨htube, hθ, hdist, hD14, fun u hu0 hu => ?_⟩
  -- assemble the gate setup of `Sec5_BBGateCertificate`
  have hprimeS : ∀ p ∈ S.Theta.image ℓ, p.Prime := by
    intro p hp
    obtain ⟨θ, hθm, rfl⟩ := Finset.mem_image.mp hp
    exact (hθ θ hθm).1
  have h14 : 14 ∣ S.D0 := Dvd.dvd.trans (Dvd.intro _ rfl) S.D0_dvd
  let G : BBGateSetup :=
    { L0 := L0
      S_primes := S.Theta.image ℓ
      u := u
      L0_pos := hL0pos
      two_dvd_L0 := Dvd.dvd.mul_right ((Dvd.intro 7 rfl).trans h14) δ
      seven_dvd_L0 := Dvd.dvd.mul_right ((Dvd.intro_left 2 rfl).trans h14) δ
      primes_prime := hprimeS
      primes_mod_eight := by
        intro p hp
        obtain ⟨θ, hθm, rfl⟩ := Finset.mem_image.mp hp
        exact hP8 _ (hθ θ hθm).2.1
      primes_not_dvd_L0 := by
        intro p hp hdvd
        obtain ⟨θ, hθm, rfl⟩ := Finset.mem_image.mp hp
        have hpr := (hθ θ hθm).1
        rcases (Nat.Prime.dvd_mul hpr).mp hdvd with h | h
        · exact absurd (Nat.le_of_dvd S.D0_pos h) (not_le.mpr (hθ θ hθm).2.2.1)
        · exact absurd (Nat.le_of_dvd hδ h) (not_le.mpr (hθ θ hθm).2.2.2.1)
      u_ne_zero := hu0
      u_val_selected := by
        intro p hp
        obtain ⟨θ, hθm, rfl⟩ := Finset.mem_image.mp hp
        exact hu θ hθm
      D_gt_fourteen := by
        rw [Finset.prod_image hinj, ← mul_div_assoc', ← hprod]
        exact hD14 }
  have hGD : G.D = 14 * ∏ θ ∈ S.Theta, (ξ0 + α - θ) := by
    simp only [BBGateSetup.D, BBGateSetup.primeProd, G]
    rw [Finset.prod_image hinj, hprod, mul_div_assoc]
  obtain ⟨s, t, z, hst⟩ := BBGateSetup.gated_test_of_gate_setup
    (bb22_of_external X.published.bb) G
  refine ⟨s, t, z, ?_⟩
  have hc : G.c = 2 * (14 * ∏ θ ∈ S.Theta, (ξ0 + α - θ)) /
      (14 * ∏ θ ∈ S.Theta, (ξ0 + α - θ) + u ^ 2) ^ 2 := by
    simp only [BBGateSetup.c, hGD]; rfl
  simpa [BBEquation, hc] using hst

end Prop54


/-! ## 4. The gated determinant-norm test is Diophantine -/

section PolyCoord

variable {K : Type*} [Field K] {σ : Type*}

theorem IsPolyFn.sum {ι : Type*} (s : Finset ι) {f : ι → (σ → K) → K}
    (hf : ∀ i ∈ s, IsPolyFn (f i)) : IsPolyFn (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPolyFn.const (σ := σ) (0 : K)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsPolyFn.prod {ι : Type*} (s : Finset ι) {f : ι → (σ → K) → K}
    (hf : ∀ i ∈ s, IsPolyFn (f i)) : IsPolyFn (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPolyFn.const (σ := σ) (1 : K)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsPolyFn.precomp {τ : Type*} {f : (σ → K) → K} (hf : IsPolyFn f) (g : σ → τ) :
    IsPolyFn (fun x : τ → K => f (x ∘ g)) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨rename g p, fun x => by rw [eval_rename, hp]⟩

variable {A : Type*} [CommRing A] [Algebra K A] {ι : Type*} [Fintype ι]
  (b : Module.Basis ι K A)

/-- An `A`-valued function of a `K`-tuple whose `b`-coordinates are all polynomial. -/
def IsPolyA (f : (σ → K) → A) : Prop :=
  ∀ k, IsPolyFn (fun x => b.repr (f x) k)

namespace IsPolyA

variable {b}

theorem const (a : A) : IsPolyA (σ := σ) b (fun _ => a) := fun _ => IsPolyFn.const _

theorem coords (g : ι → σ) :
    IsPolyA b (fun x : σ → K => b.equivFun.symm (fun k => x (g k))) := fun k =>
  ⟨X (g k), fun x => by
    rw [eval_X]
    exact (congrFun (b.equivFun.apply_symm_apply (fun k => x (g k))) k).symm⟩

theorem add {f g : (σ → K) → A} (hf : IsPolyA b f) (hg : IsPolyA b g) :
    IsPolyA b (fun x => f x + g x) := fun k => by
  simpa using IsPolyFn.add (hf k) (hg k)

theorem sub {f g : (σ → K) → A} (hf : IsPolyA b f) (hg : IsPolyA b g) :
    IsPolyA b (fun x => f x - g x) := fun k => by
  simpa using IsPolyFn.sub (hf k) (hg k)

theorem repr_mul (a c : A) (k : ι) :
    b.repr (a * c) k = ∑ i, ∑ j, b.repr a i * b.repr c j * b.repr (b i * b j) k := by
  conv_lhs => rw [← b.sum_repr a, ← b.sum_repr c]
  rw [Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]

theorem mul {f g : (σ → K) → A} (hf : IsPolyA b f) (hg : IsPolyA b g) :
    IsPolyA b (fun x => f x * g x) := fun k => by
  have e : (fun x => b.repr (f x * g x) k) = fun x =>
      ∑ i, ∑ j, b.repr (f x) i * b.repr (g x) j * b.repr (b i * b j) k :=
    funext fun x => repr_mul (f x) (g x) k
  rw [e]
  exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ =>
    IsPolyFn.mul (IsPolyFn.mul (hf i) (hg j)) (IsPolyFn.const _)

theorem pow {f : (σ → K) → A} (hf : IsPolyA b f) (n : ℕ) :
    IsPolyA b (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using const (σ := σ) (b := b) (1 : A)
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem prod {J : Type*} (s : Finset J) {f : J → (σ → K) → A}
    (hf : ∀ j ∈ s, IsPolyA b (f j)) : IsPolyA b (fun x => ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (σ := σ) (b := b) (1 : A)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem algebraMap {d : (σ → K) → K} (hd : IsPolyFn d) :
    IsPolyA b (fun x => algebraMap K A (d x)) := fun k => by
  simp only [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact IsPolyFn.mul hd (IsPolyFn.const _)

/-- The determinant norm of a polynomial `A`-valued function is a polynomial function. -/
theorem norm [DecidableEq ι] {f : (σ → K) → A} (hf : IsPolyA b f) :
    IsPolyFn (fun x => Algebra.norm K (f x)) := by
  simp only [Algebra.norm_eq_matrix_det b, Matrix.det_apply', Algebra.leftMulMatrix_eq_repr_mul]
  exact IsPolyFn.sum _ fun τ _ => (IsPolyFn.const _).mul
    (IsPolyFn.prod _ fun i _ => (mul hf (const (b i))) (τ i))

theorem precomp {τ : Type*} {f : (σ → K) → A} (hf : IsPolyA b f) (g : σ → τ) :
    IsPolyA b (fun x : τ → K => f (x ∘ g)) := fun k => IsPolyFn.precomp (hf k) g

end IsPolyA

end PolyCoord


section GatedTest

open Sec5_LocalGate

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A] [Module.Finite K A]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K A)
  {I J : Type*} [Fintype I] [Fintype J]

/-- **The gated determinant-norm test** `Test(D; (Y_ij))` of §5.3, eq. (gated-test), in a
finite `K`-algebra `A` (in the paper `A = K ⊗_ℚ F`): there are inverse witnesses
`B_ij = (D + Y_ij²)⁻¹` in `A`, the gated norm `u = N_{A/K}(1 - Z)`,
`Z = ∏_i (1 - ∏_j D B_ij)`, has `D + u² ≠ 0` in `K`, and `Φ(c)` holds for
`c = 2D/(D + u²)²` with witnesses `s, t, z ∈ K`. -/
def GatedTest (D : K) (Y : I → J → A) : Prop :=
  ∃ B : I → J → A, (∀ i j, (algebraMap K A D + Y i j ^ 2) * B i j = 1) ∧
    D + gatedNorm D B ^ 2 ≠ 0 ∧
    ∃ s t z : K, (1 - gateParameter D (gatedNorm D B)) *
      (s ^ 4 - gateParameter D (gatedNorm D B) ^ 2) *
      (t ^ 4 - gateParameter D (gatedNorm D B) ^ 2) = z ^ 2

/-- Variables of the expanded system: `D`, the `Y`-coordinates, the `B`-coordinates and
`(w, s, t, z)` with `w = (D + u²)⁻¹`. -/
abbrev GateVars (I J ι : Type*) := ((Unit ⊕ (I × J × ι)) ⊕ (I × J × ι)) ⊕ Fin 4

/-- The `A`-element with `b`-coordinates read off a coordinate block. -/
noncomputable def ofCoords {τ : Type*} (y : τ → K) (g : ι → τ) : A :=
  b.equivFun.symm (fun k => y (g k))

/-- The expanded polynomial system of the gated test. -/
def GateSystem (y : GateVars I J ι → K) : Prop :=
  (∀ p : I × J × ι,
    b.repr ((algebraMap K A (y (.inl (.inl (.inl ())))) +
        ofCoords b y (fun k => .inl (.inl (.inr (p.1, p.2.1, k)))) ^ 2) *
      ofCoords b y (fun k => .inl (.inr (p.1, p.2.1, k)))) p.2.2 = b.repr 1 p.2.2) ∧
  y (.inr 0) * (y (.inl (.inl (.inl ()))) + gatedNorm (y (.inl (.inl (.inl ()))))
      (fun i j => ofCoords b y (fun k => .inl (.inr (i, j, k)))) ^ 2) = 1 ∧
  (1 - 2 * y (.inl (.inl (.inl ()))) * y (.inr 0) ^ 2) *
      (y (.inr 1) ^ 4 - (2 * y (.inl (.inl (.inl ()))) * y (.inr 0) ^ 2) ^ 2) *
      (y (.inr 2) ^ 4 - (2 * y (.inl (.inl (.inl ()))) * y (.inr 0) ^ 2) ^ 2) = y (.inr 3) ^ 2

theorem gateSystem_isDiophantineOn :
    IsDiophantineOn (GateSystem (I := I) (J := J) b) := by
  have hD : IsPolyFn (fun y : GateVars I J ι → K => y (.inl (.inl (.inl ())))) := IsPolyFn.var _
  have hB : ∀ i j, IsPolyA b (fun y : GateVars I J ι → K =>
      ofCoords b y (fun k => .inl (.inr (i, j, k)))) := fun i j => IsPolyA.coords _
  have hN : IsPolyFn (fun y : GateVars I J ι → K => gatedNorm (y (.inl (.inl (.inl ()))))
      (fun i j => ofCoords b y (fun k => .inl (.inr (i, j, k))))) := by
    unfold gatedNorm gateComplement
    exact IsPolyA.norm (IsPolyA.sub (IsPolyA.const 1) (IsPolyA.prod _ fun i _ =>
      IsPolyA.sub (IsPolyA.const 1) (IsPolyA.prod _ fun j _ =>
        IsPolyA.mul (IsPolyA.algebraMap hD) (hB i j))))
  have hc : IsPolyFn (fun y : GateVars I J ι → K =>
      2 * y (.inl (.inl (.inl ()))) * y (.inr 0) ^ 2) :=
    ((IsPolyFn.const 2).mul hD).mul ((IsPolyFn.var _).pow 2)
  refine IsDiophantineOn.and (dio_forall fun p => dio_eq ?_ (IsPolyFn.const _))
    (IsDiophantineOn.and (dio_eq ((IsPolyFn.var _).mul (hD.add (hN.pow 2)))
      (IsPolyFn.const _)) (dio_eq ?_ ((IsPolyFn.var _).pow 2)))
  · exact IsPolyA.mul (IsPolyA.add (IsPolyA.algebraMap hD)
      (IsPolyA.pow (IsPolyA.coords _) 2)) (hB _ _) p.2.2
  · exact (((IsPolyFn.const 1).sub hc).mul (((IsPolyFn.var _).pow 4).sub (hc.pow 2))).mul
      (((IsPolyFn.var _).pow 4).sub (hc.pow 2))

theorem ofCoords_congr {τ τ' : Type*} {y : τ → K} {y' : τ' → K} {g : ι → τ} {g' : ι → τ'}
    (h : ∀ k, y (g k) = y' (g' k)) : ofCoords b y g = ofCoords b y' g' := by
  unfold ofCoords
  congr 1
  funext k
  exact h k

theorem gatedTest_iff_gateSystem (x : Unit ⊕ (I × J × ι) → K) :
    GatedTest (x (.inl ())) (fun i j => ofCoords b x (fun k => .inr (i, j, k))) ↔
      ∃ β : I × J × ι → K, ∃ v : Fin 4 → K, GateSystem b (Sum.elim (Sum.elim x β) v) := by
  have hY : ∀ (β : I × J × ι → K) (v : Fin 4 → K) (i : I) (j : J),
      ofCoords b (Sum.elim (Sum.elim x β) v) (fun k => .inl (.inl (.inr (i, j, k)))) =
        ofCoords b x (fun k => .inr (i, j, k)) := fun β v i j => ofCoords_congr b fun k => rfl
  constructor
  · rintro ⟨B, hBinv, hne, s, t, z, hst⟩
    set β : I × J × ι → K := fun p => b.repr (B p.1 p.2.1) p.2.2 with hβ
    set v : Fin 4 → K := ![(x (.inl ()) + gatedNorm (x (.inl ())) B ^ 2)⁻¹, s, t, z] with hv
    have hBc : ∀ i j, ofCoords b (Sum.elim (Sum.elim x β) v)
        (fun k => .inl (.inr (i, j, k))) = B i j := by
      intro i j
      refine (ofCoords_congr b (y' := fun k => b.repr (B i j) k) (g' := id) (fun k => rfl)).trans ?_
      simp [ofCoords, Module.Basis.equivFun_symm_apply, b.sum_repr]
    refine ⟨β, v, fun p => ?_, ?_, ?_⟩
    · simp only [Sum.elim_inl]
      rw [hY, hBc, hBinv]
    · simp only [Sum.elim_inl, Sum.elim_inr, hBc]
      simp [hv, inv_mul_cancel₀ hne]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hc : gateParameter (x (.inl ())) (gatedNorm (x (.inl ())) B) =
          2 * x (.inl ()) * ((x (.inl ()) + gatedNorm (x (.inl ())) B ^ 2)⁻¹) ^ 2 := by
        simp [gateParameter, div_eq_mul_inv, inv_pow]
      simpa [hc, hv] using hst
  · rintro ⟨β, v, hsys, hw, hst⟩
    set B : I → J → A := fun i j => ofCoords b (Sum.elim (Sum.elim x β) v)
      (fun k => .inl (.inr (i, j, k))) with hBdef
    simp only [Sum.elim_inl, Sum.elim_inr] at hw hst
    refine ⟨B, fun i j => ?_, ?_, v 1, v 2, v 3, ?_⟩
    · apply b.repr.injective
      ext k
      have := hsys (i, j, k)
      simp only [Sum.elim_inl, hY] at this
      exact this
    · intro h0
      rw [h0, mul_zero] at hw
      exact zero_ne_one hw
    · have hwv : v 0 = (x (.inl ()) + gatedNorm (x (.inl ())) B ^ 2)⁻¹ :=
        eq_inv_of_mul_eq_one_left hw
      have hc : gateParameter (x (.inl ())) (gatedNorm (x (.inl ())) B) =
          2 * x (.inl ()) * v 0 ^ 2 := by
        rw [hwv]; simp [gateParameter, div_eq_mul_inv, inv_pow]
      rw [hc]
      exact hst

/-- **The gated test is Diophantine** in the coordinates `(D, (Y_ij)_k)` of `K × A^{I×J}`
with respect to the `K`-basis `b` of `A`: the determinant norm is a polynomial in the
coordinates (`Algebra.norm_eq_matrix_det`, `Matrix.det_apply'`). -/
theorem gatedTest_isDiophantineOn_coords :
    IsDiophantineOn (fun x : Unit ⊕ (I × J × ι) → K =>
      GatedTest (x (.inl ())) (fun i j => ofCoords b x (fun k => .inr (i, j, k)))) := by
  refine IsDiophantineOn.congr (P := fun x => ∃ β : I × J × ι → K, ∃ v : Fin 4 → K,
    GateSystem b (Sum.elim (Sum.elim x β) v)) ?_ (fun x => (gatedTest_iff_gateSystem b x).symm)
  exact IsDiophantineOn.exists_tuple (IsDiophantineOn.exists_tuple (gateSystem_isDiophantineOn b))

/-- **Substituting a polynomial `D`.** For any polynomial function `d` of the free
coordinates and any choice of coordinate slots for the `Y_ij`, the test
`Test(d(x); (Y_ij(x)))` is Diophantine. -/
theorem gatedTest_isDiophantineOn {σ : Type*} {d : (σ → K) → K} (hd : IsPolyFn d)
    (Yc : I → J → ι → σ) :
    IsDiophantineOn (fun x : σ → K =>
      GatedTest (d x) (fun i j => ofCoords b x (Yc i j))) := by
  obtain ⟨pd, hpd⟩ := hd
  have h := (gatedTest_isDiophantineOn_coords (I := I) (J := J) b).pullback
    (Sum.elim (fun _ => pd) (fun p => X (Yc p.1 p.2.1 p.2.2)))
  refine h.congr fun x => ?_
  have hY : ∀ i j, ofCoords b (fun i : Unit ⊕ (I × J × ι) => eval x
      (Sum.elim (fun _ => pd) (fun p => X (Yc p.1 p.2.1 p.2.2)) i)) (fun k => .inr (i, j, k)) =
        ofCoords b x (Yc i j) := fun i j => ofCoords_congr b fun k => by simp
  simp only [hY, Sum.elim_inl, hpd]

end GatedTest


section GatedTestNumberField

open External Sec4_TubeArithmetic Sec4_NumberFieldPullback

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
  (F : Type) [Field F] [NumberField F]

/-- The `K`-basis of `𝒜 = K ⊗_ℚ F` induced by a `ℚ`-basis of `F`; coordinates in it identify
`𝒜 ≅ K^{[F : ℚ]}`. -/
noncomputable abbrev tensorBasis : Module.Basis (Fin (Module.finrank ℚ F)) K (K ⊗[ℚ] F) :=
  Algebra.TensorProduct.basis K (Module.finBasis ℚ F)

/-- **Diophantine gated test (§5.3) over a genuine number field.** In the coordinates
`(ξ, (Y_ij)_k)` of `K × (K ⊗_ℚ F)^{I×J}`, the predicate
`Tube(ξ) ∧ Test(ξ; (Y_ij))`, with `Tube` the Daans tube for `(-1, b)_K`, `(-1, b')_K`
together with `G(ξ) ≠ 0`, and `D = 14 G(ξ)` for `G = pullbackPoly Q C`, is Diophantine
over `K`. -/
theorem gated_test_isDiophantine (h52 : Daans_Lemma_5_2) (Q : ℚ) (C : Finset ℚ) {b b' : ℚ}
    (hb : 0 < b) (hb' : 0 < b') (I J : Type) [Fintype I] [Fintype J] :
    IsDiophantineOn (fun x : Unit ⊕ (I × J × Fin (Module.finrank ℚ F)) → K =>
      (DaansTube Q (-1 / 2 : K) (b : K) (-1 / 2) (b' : K) (x (.inl ())) ∧
          Polynomial.aeval (x (.inl ())) (pullbackPoly Q C) ≠ 0) ∧
        GatedTest (14 * Polynomial.aeval (x (.inl ())) (pullbackPoly Q C))
          (fun i j => ofCoords (tensorBasis (K := K) F) x (fun k => .inr (i, j, k)))) := by
  simp only [eval_pullbackPoly]
  have hG : IsPolyFn (fun x : Unit ⊕ (I × J × Fin (Module.finrank ℚ F)) → K =>
      ∏ θ ∈ pullbackRoots Q C, (x (.inl ()) - (θ : K))) :=
    IsPolyFn.prod _ fun θ _ => (IsPolyFn.var _).sub (IsPolyFn.const _)
  have hT := (isDiophantineOn_of_isDiophantine
    (tube_isDiophantine_neg_one (K := K) h52 Q hb hb')).reindex
      (fun _ => (Sum.inl () : Unit ⊕ (I × J × Fin (Module.finrank ℚ F))))
  refine IsDiophantineOn.and (IsDiophantineOn.and hT (dio_ne hG (IsPolyFn.const 0)))
    (gatedTest_isDiophantineOn (tensorBasis (K := K) F) ((IsPolyFn.const 14).mul hG)
      (fun i j k => .inr (i, j, k)))

end GatedTestNumberField


/-! ## 5. Proposition 4.1 from Jaswal's Theorems 1.6 / 10.2 -/

section Prop41Helpers

open External Sec4_TubeArithmetic Sec4_NumberFieldPullback

variable {K : Type} [Field K] [NumberField K]

theorem hasPositiveOddValuation_iff (w : External.Place K) (x : K) :
    HasPositiveOddValuation w x ↔ 0 < vw K w x ∧ Odd (vw K w x) := by
  by_cases hx : x = 0
  · subst hx
    simp only [vw_zero, lt_irrefl, false_and, iff_false]
    exact not_hasPositiveOddValuation_zero w
  constructor
  · rintro ⟨n, hn, hodd, hv⟩
    unfold ValEqAt at hv
    rw [valuation_eq_vw w hx] at hv
    have := congrArg Multiplicative.toAdd (WithZero.coe_injective hv)
    simp only [toAdd_ofAdd, neg_inj] at this
    exact this ▸ ⟨hn, hodd⟩
  · rintro ⟨hn, hodd⟩
    exact ⟨vw K w x, hn, hodd, by unfold ValEqAt; rw [valuation_eq_vw w hx]⟩

theorem valuation_lt_one_iff_vw_pos (w : External.Place K) {x : K} (hx : x ≠ 0) :
    w.valuation K x < 1 ↔ 0 < vw K w x := by
  rw [valuation_eq_vw w hx, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero,
    Multiplicative.ofAdd_lt]
  omega

/-- Jaswal's odd-contact norm is the `Sec4` source odd-contact norm for the contact set
`C_q` (as a `Finset`). -/
theorem jaswalOddContactNorm_eq (q : ℕ) (S : Finset (External.Place K)) (z : K) :
    jaswalOddContactNorm q S z =
      Sec4_TubeArithmetic.sourceOddContactNorm S (jaswalContacts q).toFinset z := by
  classical
  unfold jaswalOddContactNorm Sec4_TubeArithmetic.sourceOddContactNorm
  refine finprod_congr fun w => ?_
  have hiff : JaswalOddContact q w z ↔
      Sec4_TubeArithmetic.SourceOddContact (jaswalContacts q).toFinset w z := by
    unfold JaswalOddContact Sec4_TubeArithmetic.SourceOddContact
    simp only [hasPositiveOddValuation_iff, List.mem_toFinset]
    exact Or.comm
  by_cases h : w ∉ S ∧ JaswalOddContact q w z
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, hiff.mp h.2⟩]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, hiff.mpr h'.2⟩)]

/-- Every finite contact of `C_q` is `< 1` for `q ≥ 7`. -/
theorem jaswalContacts_lt_one (q : ℕ) (hq : 7 ≤ q) : ∀ γ ∈ jaswalContacts q, γ < 1 := by
  have hq7 : (7 : ℚ) ≤ q := by exact_mod_cast hq
  have hD : (0 : ℚ) < (q : ℚ) ^ 2 + 3 := by positivity
  intro γ hγ
  simp only [jaswalContacts, jaswalD, List.mem_cons, List.not_mem_nil, or_false] at hγ
  rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · rw [div_lt_one (by apply mul_pos (mul_pos (by linarith) (by linarith)) hD)]
    have h1 : 0 < ((q : ℚ) - 3) * ((q : ℚ) + 1) * ((q : ℚ) ^ 2 + 3) :=
      mul_pos (mul_pos (by linarith) (by linarith)) hD
    nlinarith [mul_pos (by linarith : (0 : ℚ) < q - 1) (by linarith : (0 : ℚ) < q + 3)]
  · rw [div_lt_one hD]; nlinarith
  · rw [div_lt_one (by positivity)]; nlinarith
  · rw [div_lt_one (by positivity)]; nlinarith
  · rw [div_lt_one hD]; nlinarith

theorem finite_liesAbove {p : ℕ} (hp : p ≠ 0) : {w : External.Place K | LiesAbove w p}.Finite :=
  (finite_setOf_vw_pos (K := K) (x := (p : K)) (by exact_mod_cast hp)).subset fun w hw =>
    lt_of_lt_of_le zero_lt_one (one_le_vw_natCast_of_mem w hp hw)

theorem finite_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {w : External.Place K | w.valuation K x ≠ 1}.Finite :=
  (finite_setOf_vw_ne_zero (K := K) hx).subset fun w hw h0 => hw (by
    rw [valuation_eq_vw w hx, h0]; rfl)

/-- **An admissible exceptional set exists** (the hypothesis on `Σ` before Jaswal's
Theorem 1.6), also containing all places above an auxiliary prime `q'`. -/
theorem exists_jaswalAdmissible (q q' : ℕ) (hq : q ≠ 0) (hq' : q' ≠ 0) :
    ∃ S : Finset (External.Place K), JaswalAdmissible q S ∧
      ∀ w : External.Place K, LiesAbove w q' → w ∈ S := by
  classical
  let C := jaswalContacts q
  let T : Set (External.Place K) :=
    (⋃ p ∈ (Finset.range 325).filter Nat.Prime, {w | LiesAbove w p}) ∪
    {w | LiesAbove w q} ∪ {w | LiesAbove w q'} ∪
    (⋃ γ ∈ C.toFinset.filter (· ≠ 0), {w | w.valuation K ((γ : ℚ) : K) ≠ 1}) ∪
    (⋃ γ ∈ C.toFinset, ⋃ γ' ∈ C.toFinset.filter (· ≠ γ),
      {w | w.valuation K (((γ - γ' : ℚ)) : K) ≠ 1})
  have hT : T.Finite := by
    refine (((Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_).union
      (finite_liesAbove hq)).union (finite_liesAbove hq')).union ?_ |>.union ?_
    · exact finite_liesAbove (Finset.mem_filter.mp hp).2.ne_zero
    · exact Set.Finite.biUnion (Finset.finite_toSet _) fun γ hγ =>
        finite_valuation_ne_one (by exact_mod_cast (Finset.mem_filter.mp hγ).2)
    · exact Set.Finite.biUnion (Finset.finite_toSet _) fun γ _ =>
        Set.Finite.biUnion (Finset.finite_toSet _) fun γ' hγ' =>
          finite_valuation_ne_one (by
            have := (Finset.mem_filter.mp hγ').2
            exact_mod_cast sub_ne_zero.mpr (Ne.symm this))
  refine ⟨hT.toFinset, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro w p hp hp324 hw
    rw [Set.Finite.mem_toFinset]
    refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_range]
    exact ⟨p, ⟨by omega, hp⟩, hw⟩
  · intro w hw
    rw [Set.Finite.mem_toFinset]
    exact Or.inl (Or.inl (Or.inl (Or.inr hw)))
  · intro w γ hγ hγ0 hv
    rw [Set.Finite.mem_toFinset]
    refine Or.inl (Or.inr ?_)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter, List.mem_toFinset]
    exact ⟨γ, ⟨hγ, hγ0⟩, hv⟩
  · intro w γ hγ γ' hγ' hne hv
    rw [Set.Finite.mem_toFinset]
    refine Or.inr ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter, List.mem_toFinset]
    exact ⟨γ, hγ, γ', ⟨hγ', Ne.symm hne⟩, hv⟩
  · intro w hw
    rw [Set.Finite.mem_toFinset]
    exact Or.inl (Or.inl (Or.inr hw))

end Prop41Helpers


section Prop41Core

open External Sec4_TubeArithmetic Sec4_NumberFieldPullback

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- Condition (2) forces `ξ > 2Q` under every real embedding `K →+* ℝ`. -/
theorem two_Q_lt_of_fourSquare {Q : ℚ} {ξ : K} (h : FourSquareCondition Q ξ) (φ : K →+* ℝ) :
    2 * (Q : ℝ) < φ ξ := by
  obtain ⟨a, b, c, d, hx, hne⟩ := h
  have h1 : 0 ≤ φ (ξ - 2 * (Q : K)) := by
    rw [hx]; simp only [map_add, map_pow]; positivity
  have h2 : φ (ξ - 2 * (Q : K)) ≠ 0 := fun h0 => hne (φ.injective (by rw [h0, map_zero]))
  have h3 : φ (ξ - 2 * (Q : K)) = φ ξ - 2 * (Q : ℝ) := by
    simp [map_sub, map_mul, map_ofNat, map_ratCast]
  rw [h3] at h1 h2
  exact lt_of_le_of_ne (by linarith) (by intro h; apply h2; linarith)

/-- `z - 1 = Q/ξ` is totally positive on the tube. -/
theorem totallyPositive_sub_one {Q : ℚ} (hQ : 0 < Q) {ξ : K} (h : FourSquareCondition Q ξ) :
    TotallyPositive (sourceCoordinate (Q : K) ξ - 1) := by
  intro φ
  have := two_Q_lt_of_fourSquare h φ
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  simp only [sourceCoordinate, add_sub_cancel_left, map_div₀, map_ratCast]
  exact div_pos hQR (by linarith)

/-- On the tube, `G(ξ) ≠ 0`: at any real embedding all eight roots are `≤ 0 < ξ`. -/
theorem pullbackPoly_ne_zero_of_fourSquare {Q : ℚ} (hQ : 0 < Q) {C : Finset ℚ}
    (hC : ∀ γ ∈ C, γ < 1) {ξ : K} (h : FourSquareCondition Q ξ) :
    Polynomial.aeval ξ (pullbackPoly Q C) ≠ 0 := by
  let φ : K →+* ℝ := realEmb (Classical.arbitrary (NumberField.InfinitePlace K))
  have hξ := two_Q_lt_of_fourSquare h φ
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  intro h0
  have := congrArg φ h0
  rw [eval_pullbackPoly, map_prod, map_zero, Finset.prod_eq_zero_iff] at this
  obtain ⟨θ, hθ, hz⟩ := this
  have hθ0 : (θ : ℝ) ≤ 0 := by exact_mod_cast pullbackRoots_nonpos hQ hC θ hθ
  rw [map_sub, map_ratCast] at hz
  linarith

/-- The `w`-adic step of Proposition 4.1: at a place `w` above a prime `p ∣ Q`, integrality of
`1/ξ` at `w` gives `v_w(z - 1) ≥ 1`. -/
theorem valuation_sourceCoordinate_sub_one_lt_one {Q p : ℕ} (hQ : Q ≠ 0) (hpQ : p ∣ Q)
    (w : External.Place K) (hw : LiesAbove w p) {ξ : K} (hξ : ξ ≠ 0)
    (hint : w.valuation K ξ⁻¹ ≤ 1) :
    w.valuation K (sourceCoordinate ((Q : ℚ) : K) ξ - 1) < 1 := by
  have hQK : ((Q : ℚ) : K) ≠ 0 := by exact_mod_cast hQ
  have hne : sourceCoordinate ((Q : ℚ) : K) ξ - 1 ≠ 0 := by
    simp only [sourceCoordinate, add_sub_cancel_left]; exact div_ne_zero hQK hξ
  rw [valuation_lt_one_iff_vw_pos w hne]
  have := tube_one_le_vw_z_sub_one w hQ hpQ hw hξ
    ((valuation_le_one_iff_vw_nonneg w (inv_ne_zero hξ)).mp hint)
  simp only [sourceCoordinate, Rat.cast_natCast] at this ⊢
  omega

/-- **Proposition 4.1, common core.** Given Jaswal's bound `h(z) ≤ H N_Σ(z)^κ` on a set of
`z = 1 + Q/ξ`, it pulls back to `h(ξ) ≤ C_H M_S(G(ξ))^κ` with explicit `S ⊇ Σ` and
`C_H = H c_S^κ + log 2Q > 0` (`Sec4_TubeArithmetic.height_pullback`). -/
theorem prop_4_1_core (q Q : ℕ) (hq : 7 ≤ q) (hQ : 1 ≤ Q) (Sig : Finset (External.Place K))
    (H κ : ℝ) (hH : 0 < H) (hκ : 0 < κ) (P : K → Prop)
    (hJ : ∀ ξ : K, P ξ → ξ ≠ 0 → FourSquareCondition (Q : ℚ) ξ →
      genuineWeilHeight K (sourceCoordinate ((Q : ℚ) : K) ξ) ≤
        H * jaswalOddContactNorm q Sig (sourceCoordinate ((Q : ℚ) : K) ξ) ^ κ) :
    ∃ (S : Finset (External.Place K)) (CH : ℝ), Sig ⊆ S ∧ 0 < CH ∧
      ∀ ξ : K, P ξ → ξ ≠ 0 → FourSquareCondition (Q : ℚ) ξ →
        Polynomial.aeval ξ (pullbackPoly Q (jaswalContacts q).toFinset) ≠ 0 ∧
        genuineWeilHeight K ξ ≤
          CH * genuineOddContactNorm K S
            (Polynomial.aeval ξ (pullbackPoly Q (jaswalContacts q).toFinset)) ^ κ := by
  classical
  set C := (jaswalContacts q).toFinset with hCdef
  have hC : ∀ γ ∈ C, γ < 1 := fun γ hγ =>
    jaswalContacts_lt_one q hq γ (List.mem_toFinset.mp hγ)
  have hQ0 : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have hQpos : (0 : ℚ) < Q := by exact_mod_cast hQ
  obtain ⟨S, hSig, hgood⟩ := exists_good_exceptional_set (K := K) Sig (Q : ℚ) hQ0 C
    (fun γ hγ => (hC γ hγ).ne)
  refine ⟨S, CHConst H (cSConst (normW K) S Sig) κ Q, hSig,
    CHConst_pos hH (one_le_cSConst (normW K) one_le_normW S Sig) hQ,
    fun ξ hP hξ h2 => ?_⟩
  have hG := pullbackPoly_ne_zero_of_fourSquare hQpos hC h2
  refine ⟨hG, height_pullback S Sig Q hQ C hgood H κ hH.le hκ hξ hG ?_⟩
  rw [← jaswalOddContactNorm_eq]
  exact hJ ξ hP hξ h2

end Prop41Core


section Prop41

open External Sec4_TubeArithmetic Sec4_NumberFieldPullback

theorem padicValRat_mul_prime (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) (hpm : ¬ p ∣ m) :
    padicValRat p ((m : ℚ) * (p : ℚ)) = 1 := by
  have := Fact.mk hp
  rw [padicValRat.mul (by exact_mod_cast hm) (by exact_mod_cast hp.ne_zero),
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hpm, padicValRat.self hp.one_lt]
  simp

/-- The data produced by Proposition 4.1: the prime `q` of Jaswal's curve `C_q`, the
modulus `Q`, the finite set `R` of places where condition (1) is imposed, quaternion
parameters `b, b'` (for `(-1, b)_K`, `(-1, b')_K`) with `v_p(b) = v_p(b') = 1` at the prime
below each place of `R`, and the constants. -/
def Prop41Conclusion (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K] :
    Prop :=
  ∃ (q Q : ℕ) (b b' : ℚ) (R S : Finset (External.Place K)) (CH κ : ℝ),
    7 ≤ q ∧ 1 ≤ Q ∧ 0 < b ∧ 0 < b' ∧ 0 < CH ∧ 0 < κ ∧
    (∀ w ∈ R, ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ Q ∧ UnramifiedAbove w p ∧
      Ideal.absNorm w.asIdeal = p ∧ padicValRat p b = 1 ∧ padicValRat p b' = 1) ∧
    ((¬ ∃ r : K, r ^ 2 = 3) → Q = q ∧ q % 12 = 7 ∧ 324 < q) ∧
    ((∃ r : K, r ^ 2 = 3) → ∃ q' : ℕ, q'.Prime ∧ q' ≠ q ∧ Q = q * q' ∧
      q % 12 = 11 ∧ q' % 12 = 11) ∧
    ∀ ξ : K, ξ ≠ 0 → FourSquareCondition (Q : ℚ) ξ → (∀ w ∈ R, w.valuation K ξ⁻¹ ≤ 1) →
      Polynomial.aeval ξ (pullbackPoly Q (jaswalContacts q).toFinset) ≠ 0 ∧
      genuineWeilHeight K ξ ≤
        CH * genuineOddContactNorm K S
          (Polynomial.aeval ξ (pullbackPoly Q (jaswalContacts q).toFinset)) ^ κ

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- **Proposition 4.1, Case 1** (`√3 ∉ K`): Jaswal's Lemma 3.1 gives `q > 324`,
`q ≡ 7 (mod 12)` with a degree-one unramified place `𝔮 | q`; Jaswal's Theorem 1.6 is
pulled back along `z = 1 + q/ξ`. -/
theorem prop_4_1_case1 (X : ExternalInputs) (h3 : ¬ ∃ r : K, r ^ 2 = 3) :
    Prop41Conclusion K := by
  obtain ⟨q, ⟨hqp, hq12, qq, hun, hnorm⟩, hq324⟩ :=
    (X.published.jaswal_3_1 K h3).exists_gt 324
  have hq7 : 7 ≤ q := by omega
  obtain ⟨S0, hadm, -⟩ := exists_jaswalAdmissible (K := K) q q hqp.ne_zero hqp.ne_zero
  obtain ⟨-, H, κ, hH, hκ, hbound⟩ := X.published.jaswal_1_6 K q qq S0 hqp hq12 hun
    ⟨1, odd_one, by simp [hnorm]⟩ hadm
  have hQpos : (0 : ℚ) < ((q : ℕ) : ℚ) := by exact_mod_cast hqp.pos
  obtain ⟨S, CH, -, hCH, hmain⟩ := prop_4_1_core (K := K) q q hq7 hqp.one_lt.le S0 H κ hH hκ
    (fun ξ => qq.valuation K ξ⁻¹ ≤ 1) (fun ξ hP hξ h2 => hbound _
      (jaswal_lemma_3_2_b q hq7 qq _
        (valuation_sourceCoordinate_sub_one_lt_one hqp.ne_zero (dvd_refl q) qq hun.1 hξ hP)
        (totallyPositive_sub_one hQpos h2)))
  refine ⟨q, q, 3 * q, 11 * q, {qq}, S, CH, κ, hq7, hqp.one_lt.le, by positivity,
    by positivity, hCH, hκ, ?_, fun _ => ⟨rfl, hq12, hq324⟩, fun h => absurd h h3,
    fun ξ hξ h2 hR => hmain ξ (hR qq (Finset.mem_singleton_self _)) hξ h2⟩
  intro w hw
  rw [Finset.mem_singleton] at hw
  subst hw
  refine ⟨q, hqp, by omega, dvd_refl q, hun, hnorm, ?_, ?_⟩
  · have := padicValRat_mul_prime q 3 hqp (by norm_num)
      (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    exact_mod_cast this
  · have := padicValRat_mul_prime q 11 hqp (by norm_num)
      (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    exact_mod_cast this

/-- **Proposition 4.1, Case 2** (`√3 ∈ K`): Jaswal's Lemma 10.3 gives a tube datum at two
primes `(q, 𝔮, q', 𝔮')`, `q ≡ q' ≡ 11 (mod 12)`; Jaswal's Theorem 10.2 is pulled back along
`z = 1 + qq'/ξ`. -/
theorem prop_4_1_case2 (X : ExternalInputs) (h3 : ∃ r : K, r ^ 2 = 3) :
    Prop41Conclusion K := by
  classical
  obtain ⟨q, qq, q', qq', hdat, hq12, hq'12⟩ := X.published.jaswal_10_3 K h3
  have hdat' := hdat
  obtain ⟨⟨hqp, hq7, hq4, hun, hnorm⟩, ⟨hq'p, hq'dvd, hun', hnorm', -⟩⟩ := hdat'
  have hne : q' ≠ q := fun h => hq'dvd (by rw [h]; exact ⟨6 * (q ^ 2 + 3), by ring⟩)
  obtain ⟨S0, hadm, hS0⟩ := exists_jaswalAdmissible (K := K) q q' hqp.ne_zero hq'p.ne_zero
  obtain ⟨-, H, κ, hH, hκ, hbound⟩ :=
    X.published.jaswal_10_2 K q qq q' qq' S0 h3 hdat hadm hS0
  have hQ0 : q * q' ≠ 0 := Nat.mul_ne_zero hqp.ne_zero hq'p.ne_zero
  have hQpos : (0 : ℚ) < ((q * q' : ℕ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hQ0
  obtain ⟨S, CH, -, hCH, hmain⟩ := prop_4_1_core (K := K) q (q * q') hq7
    (Nat.one_le_iff_ne_zero.mpr hQ0) S0 H κ hH hκ
    (fun ξ => qq.valuation K ξ⁻¹ ≤ 1 ∧ qq'.valuation K ξ⁻¹ ≤ 1) (fun ξ hP hξ h2 => hbound _
      (jaswal_lemma_10_4_b q hq7 qq qq' _
        (valuation_sourceCoordinate_sub_one_lt_one hQ0 (Dvd.intro _ rfl) qq hun.1 hξ hP.1)
        (valuation_sourceCoordinate_sub_one_lt_one hQ0 (Dvd.intro_left _ rfl) qq' hun'.1 hξ
          hP.2)
        (totallyPositive_sub_one hQpos h2)))
  have hqq' : ¬ q ∣ q' := fun h => hne ((Nat.prime_dvd_prime_iff_eq hqp hq'p).mp h).symm
  have hq'q : ¬ q' ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq'p hqp).mp h)
  refine ⟨q, q * q', q * q', q * q', {qq, qq'}, S, CH, κ, hq7,
    Nat.one_le_iff_ne_zero.mpr hQ0, by exact_mod_cast hQpos, by exact_mod_cast hQpos, hCH, hκ, ?_,
    fun h => absurd h3 h, fun _ => ⟨q', hq'p, hne, rfl, hq12, hq'12⟩,
    fun ξ hξ h2 hR => hmain ξ ⟨hR qq (by simp), hR qq' (by simp)⟩ hξ h2⟩
  have hv1 : padicValRat q ((q : ℚ) * (q' : ℚ)) = 1 := by
    rw [mul_comm]; exact padicValRat_mul_prime q q' hqp hq'p.ne_zero hqq'
  have hv2 : padicValRat q' ((q : ℚ) * (q' : ℚ)) = 1 :=
    padicValRat_mul_prime q' q hq'p hqp.ne_zero hq'q
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact ⟨q, hqp, hq4, Dvd.intro _ rfl, hun, hnorm, by exact_mod_cast hv1,
      by exact_mod_cast hv1⟩
  · rw [Finset.mem_singleton] at hw
    subst hw
    exact ⟨q', hq'p, by omega, Dvd.intro_left _ rfl, hun', hnorm', by exact_mod_cast hv2,
      by exact_mod_cast hv2⟩

/-- **Proposition 4.1 (pulled-back height inequality) from the external inputs**, on a
genuine totally real number field: Jaswal's Lemma 3.1 / Theorem 1.6 (`√3 ∉ K`) or
Lemma 10.3 / Theorem 10.2 (`√3 ∈ K`), pulled back through
`Sec4_TubeArithmetic.height_pullback`. -/
theorem prop_4_1_from_external (X : ExternalInputs) : Prop41Conclusion K := by
  by_cases h3 : ∃ r : K, r ^ 2 = 3
  · exact prop_4_1_case2 X h3
  · exact prop_4_1_case1 X h3

end Prop41


section Prop41Tube

open External Sec4_TubeArithmetic Sec4_NumberFieldPullback

/-- **Residual local hypothesis (not in Mathlib): the local Hilbert symbol `(-1, b)_w`.**
Let `w` be a finite place of a number field `K` of absolute norm `p`, unramified over a
prime `p ≡ 3 (mod 4)` (so `K_w ≅ ℚ_p`), and let `v_p(b) = 1`. Then `(-1, b)_K ≅ [-1/2, b)_K`
does not split over `K_w`, i.e. `b` is not of the form `x² + xy + y²/2 = ((2x + y)² + y²)/4`
in `K_w`. This is the classical computation `(-1, b)_p = (-1/p)^{v_p(b)} = -1`; it needs the
residue field of `w.adicCompletion K`, which Mathlib does not yet connect to `𝓞 K ⧸ w`. -/
def NegOneQuaternionRamified : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (b : ℚ) (p : ℕ) (w : External.Place K),
    p.Prime → p % 4 = 3 → UnramifiedAbove w p → Ideal.absNorm w.asIdeal = p →
    padicValRat p b = 1 → DaansRamified (-1 / 2 : K) (b : K) w

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- **Proposition 4.1 on the Diophantine Daans tube.** For `Q, b, b'` from
`prop_4_1_from_external`, the tube `ξ ≠ 0 ∧ (2) ∧ ξ⁻¹ ∈ T((-1, b)_K, (-1, b')_K)` is
Diophantine over `K` (Daans, Lemma 5.2), and each of its points satisfies `G(ξ) ≠ 0` and
`h(ξ) ≤ C_H M_S(G(ξ))^κ`. The only bridge used is `NegOneQuaternionRamified`. -/
theorem prop_4_1_tube (X : ExternalInputs) (hram : NegOneQuaternionRamified) :
    ∃ (q Q : ℕ) (b b' : ℚ) (S : Finset (External.Place K)) (CH κ : ℝ),
      7 ≤ q ∧ 1 ≤ Q ∧ 0 < b ∧ 0 < b' ∧ 0 < CH ∧ 0 < κ ∧
      IsDiophantine (DaansTube (Q : ℚ) (-1 / 2 : K) (b : K) (-1 / 2) (b' : K)) ∧
      ∀ ξ : K, DaansTube (Q : ℚ) (-1 / 2 : K) (b : K) (-1 / 2) (b' : K) ξ →
        Polynomial.aeval ξ (pullbackPoly Q (jaswalContacts q).toFinset) ≠ 0 ∧
        genuineWeilHeight K ξ ≤
          CH * genuineOddContactNorm K S
            (Polynomial.aeval ξ (pullbackPoly Q (jaswalContacts q).toFinset)) ^ κ := by
  obtain ⟨q, Q, b, b', R, S, CH, κ, hq, hQ, hb, hb', hCH, hκ, hR, -, -, hmain⟩ :=
    prop_4_1_from_external (K := K) X
  refine ⟨q, Q, b, b', S, CH, κ, hq, hQ, hb, hb', hCH, hκ,
    tube_isDiophantine_neg_one X.published.daans_5_2 Q hb hb', fun ξ ⟨hξ, h2, hT⟩ => ?_⟩
  refine hmain ξ hξ h2 fun w hw => ?_
  obtain ⟨p, hp, hp4, -, hun, hnorm, hvb, hvb'⟩ := hR w hw
  exact hT w (hram K b p w hp hp4 hun hnorm hvb) (hram K b' p w hp hp4 hun hnorm hvb')

end Prop41Tube

/-! ## Axiom audit -/

#print axioms daans_semilocal_isDiophantine
#print axioms fourSquareCondition_isDiophantine
#print axioms tube_isDiophantine
#print axioms tube_isDiophantine_neg_one
#print axioms tube_contains_rat
#print axioms tube_point_totally_positive
#print axioms prop_4_1_from_external
#print axioms prop_4_1_tube
#print axioms prop_5_4_from_external
#print axioms gatedTest_isDiophantineOn
#print axioms gated_test_isDiophantine

end TotallyRealH10.Wave3_TubeAndGate
