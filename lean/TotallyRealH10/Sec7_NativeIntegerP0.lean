import TotallyRealH10.ExternalInputs
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace TotallyRealH10.Sec7_NativeIntegerP0

/-!
# Native integer recognition at the completely split prime `p₀`

This file formalizes the algebraic skeleton of §7.2 of
`paper/totally-real-h10.tex`:

* the formal-group multiplication identity
  `t([n]W) = n t(W) + t(W)^2 g_n(t(W))`;
* the resulting formula for the semilocal auxiliary element
  `α_W = (n - x)/t(W) + g_n(t(W))`;
* the transfer of integrality of `α_W` and `g_n(t(W))` to the quotient
  `(n - x)/t(W)`, and hence to the valuation lower bound
  `v(x - n) ≥ v(t(W))`;
* the product-formula/height contradiction which forces `x = n`;
* the Daans semilocal-ring definability input;
* the elementary-symmetric-coefficient form of the split quartic
  characteristic-polynomial integrality criterion.
-/

/-- An element of a field is an ordinary integer if it is the image of `ℤ`. -/
def IsRationalInteger {K : Type*} [Field K] (x : K) : Prop :=
  ∃ n : ℤ, x = (n : K)

/-- The fixed data used in the native-integer predicate at the completely split
prime `p₀`.  The fields record exactly the analytic and finite-index inputs
needed in the proof of Theorem `thm:nat-recognition`.

`product_formula` is the product-formula consequence which, at the `d`
degree-one places above the completely split prime `p₀`, gives
`t₀ H log p₀ ≤ h(x - n)`.  `integer_certificate` is the finite-index
formal-subgroup input that every integer admits an allowed height certificate. -/
structure NativeIntegerSetup (K : TotallyRealField) where
  p0 : ℕ
  p0_prime : Nat.Prime p0
  p0Places : Finset K.Place
  p0Places_card : p0Places.card = K.deg
  t0 : ℕ
  t0_pos : 0 < t0
  c2 : ℝ
  c2_nonneg : 0 ≤ c2
  logP0 : ℝ
  logP0_pos : 0 < logP0
  /-- The choice `t₀ > (C₂ + 2 log 2)/log p₀`. -/
  t0_large : c2 + 2 * Real.log 2 < (t0 : ℝ) * logP0
  /-- The height triangle inequality with the archimedean factor `log 2`. -/
  height_triangle : ∀ a b : K.carrier,
    K.height (a + b) ≤ K.height a + K.height b + Real.log 2
  /-- The height is invariant under sign. -/
  height_neg : ∀ a : K.carrier, K.height (-a) = K.height a
  /-- The height of an integer grows at most like `H log 2` when
  `max(1, |n|) ≤ 2^H`. -/
  height_int_le : ∀ (n : ℤ) (H : ℕ),
    max 1 (Int.natAbs n) ≤ (2 : ℕ) ^ H →
      K.height ((n : K.carrier)) ≤ (H : ℝ) * Real.log 2
  /-- The finite-index/formal-subgroup completeness certificate for integers:
  supplies the height bound `H` and at each place `w | p₀` a formal-group point
  parameter `t = t_E(W) ≠ 0` of high valuation and integral remainder `g = g_n(t)`. -/
  integer_certificate : ∀ n : ℤ, ∃ H : ℕ,
    1 ≤ H ∧
    max 1 (Int.natAbs n) ≤ (2 : ℕ) ^ H ∧
    K.height ((n : K.carrier)) ≤ c2 * (H : ℝ) ∧
    ∀ w ∈ p0Places,
      ∃ (F : Type) (_ : Field F) (_ : Algebra K.carrier F)
        (V : F → ℤ) (_ : ∀ a b : F, 0 ≤ V a → 0 ≤ V b → 0 ≤ V (a - b))
        (_ : ∀ a b : F, a ≠ 0 → b ≠ 0 → V (a / b) = V a - V b)
        (_ : ∀ a : F, V (-a) = V a)
        (t g : F), t ≠ 0 ∧ 0 ≤ V g ∧ ((t0 * H : ℕ) : ℤ) ≤ V t ∧
        V (algebraMap K.carrier F (n : K.carrier) - (n : F)) = K.val w ((n : K.carrier) - (n : K.carrier))
  /-- Product formula at the completely split fibre above `p₀`. -/
  product_formula : ∀ (H : ℕ) (y : K.carrier), y ≠ 0 →
    (∀ w ∈ p0Places, ((t0 * H : ℕ) : ℤ) ≤ K.val w y) →
      (t0 : ℝ) * (H : ℝ) * logP0 ≤ K.height y

/-- Integer-valued local integrality data suitable for the convention `val 0 = 0`.
The division identity is imposed only when both arguments are nonzero. -/
structure IntegralityValuation (F : Type*) [Field F] where
  val : F → ℤ
  integral_sub : ∀ a b : F, 0 ≤ val a → 0 ≤ val b → 0 ≤ val (a - b)
  val_div : ∀ a b : F, a ≠ 0 → b ≠ 0 → val (a / b) = val a - val b
  val_neg : ∀ a : F, val (-a) = val a

/-- Integrality at a local valuation. -/
def IntegralAt {F : Type*} [Field F] (V : IntegralityValuation F) (z : F) : Prop :=
  0 ≤ V.val z

/-- The formal-group expansion for multiplication by an integer:
if `t' = n t + t² g`, then
`(t' - x t)/t² = (n - x)/t + g`.
This is exactly the formal identity used for `α_W` in the text. -/
theorem formal_multiplication_alpha
    {K : TotallyRealField} (F : Type*) [Field F] [Algebra K.carrier F]
    (n : ℤ) (x : K.carrier) (t g : F) (ht : t ≠ 0) :
    (((n : F) * t + t ^ 2 * g - (algebraMap K.carrier F x) * t) / t ^ 2)
      = ((n : F) - algebraMap K.carrier F x) / t + g := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  field_simp [ht, ht2]; ring

/-- If `α` is the semilocal auxiliary element and the formal-group remainder
`g` is integral, then the quotient `(n - x)/t` is integral. -/
theorem quotient_integral_of_alpha
    {K : TotallyRealField} (F : Type*) [Field F] [Algebra K.carrier F]
    (V : IntegralityValuation F) (n : ℤ) (x : K.carrier)
    (t g alpha : F) (ht : t ≠ 0)
    (halpha : alpha =
      (((n : F) * t + t ^ 2 * g - (algebraMap K.carrier F x) * t) / t ^ 2))
    (hValpha : IntegralAt V alpha) (hVg : IntegralAt V g) :
    IntegralAt V (((n : F) - algebraMap K.carrier F x) / t) := by
  have hEq : alpha - g = ((n : F) - algebraMap K.carrier F x) / t := by
    rw [halpha]
    rw [formal_multiplication_alpha F n x t g ht]
    ring
  rw [← hEq]
  change 0 ≤ V.val (alpha - g)
  exact V.integral_sub alpha g hValpha hVg

/-- For `x ≠ n`, integrality of the quotient gives
`v(t) ≤ v(x - n)`. Equality `x = n` is handled before using valuations. -/
theorem valuation_lower_of_integral_quotient
    {K : TotallyRealField} (F : Type*) [Field F] [Algebra K.carrier F]
    (V : IntegralityValuation F) (n : ℤ) (x : K.carrier) (t : F)
    (ht : t ≠ 0) (hx : x ≠ (n : K.carrier))
    (hq : IntegralAt V (((n : F) - algebraMap K.carrier F x) / t)) :
    V.val t ≤ V.val (algebraMap K.carrier F x - (n : F)) := by
  have hnum : (n : F) - algebraMap K.carrier F x ≠ 0 := by
    intro hz
    have heq : algebraMap K.carrier F x = algebraMap K.carrier F (n : K.carrier) := by
      simpa only [map_intCast] using (sub_eq_zero.mp hz).symm
    exact hx ((algebraMap K.carrier F).injective heq)
  have hdiv : V.val (((n : F) - algebraMap K.carrier F x) / t)
      = V.val ((n : F) - algebraMap K.carrier F x) - V.val t :=
    V.val_div ((n : F) - algebraMap K.carrier F x) t hnum ht
  have hq' : 0 ≤ V.val ((n : F) - algebraMap K.carrier F x) - V.val t := by
    have hq0 : 0 ≤ V.val (((n : F) - algebraMap K.carrier F x) / t) := hq
    rwa [hdiv] at hq0
  have hneg : algebraMap K.carrier F x - (n : F)
      = -(((n : F) - algebraMap K.carrier F x)) :=
    (neg_sub (n : F) (algebraMap K.carrier F x)).symm
  rw [hneg, V.val_neg]
  linarith

/-- Combining the formal multiplication identity with the integrality of
`α_W` and of the remainder yields the local valuation lower bound. -/
theorem formal_series_valuation_lower
    {K : TotallyRealField} (F : Type*) [Field F] [Algebra K.carrier F]
    (V : IntegralityValuation F) (n : ℤ) (x : K.carrier)
    (t g alpha : F) (ht : t ≠ 0)
    (halpha : alpha =
      (((n : F) * t + t ^ 2 * g - (algebraMap K.carrier F x) * t) / t ^ 2))
    (hValpha : IntegralAt V alpha) (hVg : IntegralAt V g)
    (hx : x ≠ (n : K.carrier)) :
    V.val t ≤ V.val (algebraMap K.carrier F x - (n : F)) :=
  valuation_lower_of_integral_quotient F V n x t ht hx
    (quotient_integral_of_alpha F V n x t g alpha ht halpha hValpha hVg)

/-- The local algebraic data used by the formal-group argument above `w | p₀`.
In the manuscript realization, `t` is `t_E(W)`, `g` is `g_n(t_E(W))`, and
`alpha` is `α_W`. The last field transports the local valuation to `w`. -/
structure LocalFormalWitness
    (K : TotallyRealField) (S : NativeIntegerSetup K)
    (x : K.carrier) (w : K.Place) (n : ℤ) (H : ℕ) where
  F : Type
  [fieldF : Field F]
  [algKF : Algebra K.carrier F]
  V : IntegralityValuation F
  t : F
  g : F
  alpha : F
  t_ne_zero : t ≠ 0
  halpha : alpha =
    (((n : F) * t + t ^ 2 * g - (algebraMap K.carrier F x) * t) / t ^ 2)
  hVg : IntegralAt V g
  hValpha : IntegralAt V alpha
  /-- `v_l(t_E(W)) ≥ t₀ H`. -/
  t_high : ((S.t0 * H : ℕ) : ℤ) ≤ V.val t
  /-- Compatibility of the local `F`-valuation with `v_w` on `K`. -/
  val_bridge : V.val (algebraMap K.carrier F x - (n : F)) =
    K.val w (x - (n : K.carrier))

/-- The conditional recognition predicate. The integer index and local
certificates are quantified in the ambient logic. Its positive-existential
realization over `K` is a separate obligation from the manuscript. -/
def NatK {K : TotallyRealField} (S : NativeIntegerSetup K)
    (x : K.carrier) : Prop :=
  ∃ (n : ℤ) (H : ℕ),
    1 ≤ H ∧
    max 1 (Int.natAbs n) ≤ (2 : ℕ) ^ H ∧
    K.height x ≤ S.c2 * (H : ℝ) ∧
    ∀ w ∈ S.p0Places,
      Nonempty (LocalFormalWitness K S x w n H)

/-- The local formal-group certificate implies the required valuation
lower bound at the corresponding global place. -/
theorem local_formal_witness_valuation
    {K : TotallyRealField} {S : NativeIntegerSetup K}
    {x : K.carrier} {w : K.Place} {n : ℤ} {H : ℕ}
    (L : LocalFormalWitness K S x w n H) (hx : x ≠ (n : K.carrier)) :
    ((S.t0 * H : ℕ) : ℤ) ≤ K.val w (x - (n : K.carrier)) := by
  letI := L.fieldF
  letI := L.algKF
  have h := formal_series_valuation_lower L.F L.V n x L.t L.g L.alpha
    L.t_ne_zero L.halpha L.hValpha L.hVg hx
  have h2 : ((S.t0 * H : ℕ) : ℤ) ≤
      L.V.val (algebraMap K.carrier L.F x - (n : L.F)) :=
    le_trans L.t_high h
  rw [L.val_bridge] at h2
  exact h2

/-- Product formula and the choice of `t₀` rule out a nonzero difference. -/
theorem p0_valuation_contradiction
    {K : TotallyRealField} (S : NativeIntegerSetup K)
    {H : ℕ} {y : K.carrier} (hH : 0 < H) (hy : y ≠ 0)
    (hval : ∀ w ∈ S.p0Places, ((S.t0 * H : ℕ) : ℤ) ≤ K.val w y)
    (hheight : K.height y ≤ (S.c2 + 2 * Real.log 2) * (H : ℝ)) : False := by
  have hprod := S.product_formula H y hy hval
  have hHr : (0 : ℝ) < (H : ℝ) := by
    exact_mod_cast hH
  have hcontr : ((S.t0 : ℝ) * S.logP0) * (H : ℝ) ≤
      (S.c2 + 2 * Real.log 2) * (H : ℝ) := by
    calc
      ((S.t0 : ℝ) * S.logP0) * (H : ℝ)
          = (S.t0 : ℝ) * (H : ℝ) * S.logP0 := by ring
      _ ≤ K.height y := hprod
      _ ≤ (S.c2 + 2 * Real.log 2) * (H : ℝ) := hheight
  have hAB : (S.t0 : ℝ) * S.logP0 ≤ S.c2 + 2 * Real.log 2 := by
    by_contra hlt
    have hlt' : S.c2 + 2 * Real.log 2 < (S.t0 : ℝ) * S.logP0 :=
      not_le.mp hlt
    have hmul : (S.c2 + 2 * Real.log 2) * (H : ℝ) <
        ((S.t0 : ℝ) * S.logP0) * (H : ℝ) :=
      mul_lt_mul_of_pos_right hlt' hHr
    exact (not_lt_of_ge hcontr) hmul
  linarith [S.t0_large]

/-- Soundness of native-integer recognition: any certified `x` is an ordinary
integer. -/
theorem natK_sound {K : TotallyRealField} {S : NativeIntegerSetup K}
    {x : K.carrier} (h : NatK S x) : IsRationalInteger x := by
  rcases h with ⟨n, H, hH, hn, hx, hcert⟩
  refine ⟨n, ?_⟩
  by_contra hne
  have hy : x - (n : K.carrier) ≠ 0 := by
    intro hzero
    exact hne (sub_eq_zero.mp hzero)
  have hval : ∀ w ∈ S.p0Places,
      ((S.t0 * H : ℕ) : ℤ) ≤ K.val w (x - (n : K.carrier)) := by
    intro w hw
    rcases hcert w hw with ⟨L⟩
    exact local_formal_witness_valuation L hne
  have hheight : K.height (x - (n : K.carrier)) ≤
      (S.c2 + 2 * Real.log 2) * (H : ℝ) := by
    have h1 : K.height (x - (n : K.carrier)) ≤
        K.height x + K.height ((n : K.carrier)) + Real.log 2 := by
      calc
        K.height (x - (n : K.carrier))
            = K.height (x + (-(n : K.carrier))) := by rw [sub_eq_add_neg]
        _ ≤ K.height x + K.height (-(n : K.carrier)) + Real.log 2 :=
            S.height_triangle x (-(n : K.carrier))
        _ = K.height x + K.height ((n : K.carrier)) + Real.log 2 := by
            rw [S.height_neg]
    have h2 : K.height x + K.height ((n : K.carrier)) + Real.log 2 ≤
        S.c2 * (H : ℝ) + (H : ℝ) * Real.log 2 + Real.log 2 := by
      linarith [hx, S.height_int_le n H hn]
    have h3 : S.c2 * (H : ℝ) + (H : ℝ) * Real.log 2 + Real.log 2 ≤
        (S.c2 + 2 * Real.log 2) * (H : ℝ) := by
      have hHr : (1 : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast hH
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    exact le_trans h1 (le_trans h2 h3)
  exact p0_valuation_contradiction S
    (lt_of_lt_of_le Nat.zero_lt_one hH) hy hval hheight

/-- Completeness at ordinary integers from `integer_certificate`, constructing
`LocalFormalWitness` at each place and proving the required cancellation. -/
theorem natK_complete {K : TotallyRealField} (S : NativeIntegerSetup K)
    (n : ℤ) : NatK S ((n : K.carrier)) := by
  obtain ⟨H, hH, hn, hheight, hloc⟩ := S.integer_certificate n
  refine ⟨n, H, hH, hn, hheight, ?_⟩
  intro w hw
  obtain ⟨F, instF, instAlg, valF, hsub, hdiv, hneg, t, g, ht, hVg, hthigh, hbridge⟩ :=
    hloc w hw
  letI := instF
  letI := instAlg
  have hcast : algebraMap K.carrier F (n : K.carrier) = (n : F) := map_intCast _ n
  have halpha_eq : g = (((n : F) * t + t ^ 2 * g - algebraMap K.carrier F (n : K.carrier) * t) / t ^ 2) := by
    rw [hcast]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp [ht2]
    ring
  exact ⟨{
    F := F
    V := ⟨valF, hsub, hdiv, hneg⟩
    t := t
    g := g
    alpha := g
    t_ne_zero := ht
    halpha := halpha_eq
    hVg := hVg
    hValpha := hVg
    t_high := hthigh
    val_bridge := hbridge
  }⟩

/-- **Native integer recognition.**  Under the fixed setup above,
`Nat_K(x)` holds exactly when `x` is an ordinary integer in `K`. -/
theorem native_integer_recognition {K : TotallyRealField}
    (S : NativeIntegerSetup K) (x : K.carrier) :
    NatK S x ↔ IsRationalInteger x := by
  constructor
  · intro h
    exact natK_sound h
  · rintro ⟨n, rfl⟩
    exact natK_complete S n

/-- Alias matching the label `thm:nat-recognition`. -/
theorem nat_recognition {K : TotallyRealField} (S : NativeIntegerSetup K)
    (x : K.carrier) : NatK S x ↔ IsRationalInteger x :=
  native_integer_recognition S x

/-- Soundness alias. -/
theorem native_integer_soundness {K : TotallyRealField}
    (S : NativeIntegerSetup K) {x : K.carrier} (h : NatK S x) :
    IsRationalInteger x :=
  natK_sound h

/-- Completeness alias. -/
theorem native_integer_completeness {K : TotallyRealField}
    (S : NativeIntegerSetup K) (n : ℤ) : NatK S ((n : K.carrier)) :=
  natK_complete S n

/-- Daans' theorem gives existential definability of the semilocal valuation
ring `O_{K,p₀} = ⋂_{w | p₀} O_{K,w}`. -/
theorem p0_semilocal_diophantine (K : TotallyRealField) (hGen : GenuineTotallyReal K)
    (S : NativeIntegerSetup K) :
    TotallyRealH10.IsDiophantine
      (fun x : K.carrier => ∀ w ∈ S.p0Places, 0 ≤ K.val w x) :=
  TotallyRealH10.daans_semilocal_ring K hGen S.p0Places

/-! ## The split quartic characteristic-polynomial criterion

When `p₀` splits completely in the quartic field `F`, the characteristic
polynomial of `α_W` over `K_w` is a product of four linear factors.  Its four
nonleading coefficients are, up to signs, the elementary symmetric functions
`e₁, e₂, e₃, e₄` of the four local conjugates.  The following lemma records the
nontrivial forward integrality direction: if the four local conjugates lie in
a subring `O`, then all four nonleading coefficients lie in `O`. -/

/-- First elementary symmetric function of four elements. -/
def e1 {A : Type*} [AddCommMonoid A] (a : Fin 4 → A) : A :=
  a 0 + a 1 + a 2 + a 3

/-- Second elementary symmetric function of four elements. -/
def e2 {A : Type*} [CommSemiring A] (a : Fin 4 → A) : A :=
  a 0 * a 1 + a 0 * a 2 + a 0 * a 3 +
    a 1 * a 2 + a 1 * a 3 + a 2 * a 3

/-- Third elementary symmetric function of four elements. -/
def e3 {A : Type*} [CommSemiring A] (a : Fin 4 → A) : A :=
  a 0 * a 1 * a 2 + a 0 * a 1 * a 3 +
    a 0 * a 2 * a 3 + a 1 * a 2 * a 3

/-- Fourth elementary symmetric function of four elements. -/
def e4 {A : Type*} [CommSemiring A] (a : Fin 4 → A) : A :=
  a 0 * a 1 * a 2 * a 3

/-- If all four local conjugates are integral, then all four nonleading
coefficients of the split quartic characteristic polynomial are integral. -/
theorem split_quartic_nonleading_coefficients_integral
    {A : Type*} [CommRing A] (O : Subring A) (a : Fin 4 → A)
    (ha : ∀ i : Fin 4, a i ∈ O) :
    e1 a ∈ O ∧ e2 a ∈ O ∧ e3 a ∈ O ∧ e4 a ∈ O := by
  have h0 : a 0 ∈ O := ha 0
  have h1 : a 1 ∈ O := ha 1
  have h2 : a 2 ∈ O := ha 2
  have h3 : a 3 ∈ O := ha 3
  have h012 : a 0 * a 1 * a 2 ∈ O :=
    O.mul_mem (O.mul_mem h0 h1) h2
  have h013 : a 0 * a 1 * a 3 ∈ O :=
    O.mul_mem (O.mul_mem h0 h1) h3
  have h023 : a 0 * a 2 * a 3 ∈ O :=
    O.mul_mem (O.mul_mem h0 h2) h3
  have h123 : a 1 * a 2 * a 3 ∈ O :=
    O.mul_mem (O.mul_mem h1 h2) h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · change a 0 + a 1 + a 2 + a 3 ∈ O
    exact O.add_mem (O.add_mem (O.add_mem h0 h1) h2) h3
  · change a 0 * a 1 + a 0 * a 2 + a 0 * a 3 +
      a 1 * a 2 + a 1 * a 3 + a 2 * a 3 ∈ O
    exact O.add_mem
      (O.add_mem
        (O.add_mem
          (O.add_mem
            (O.add_mem (O.mul_mem h0 h1) (O.mul_mem h0 h2))
            (O.mul_mem h0 h3))
          (O.mul_mem h1 h2))
        (O.mul_mem h1 h3))
      (O.mul_mem h2 h3)
  · change a 0 * a 1 * a 2 + a 0 * a 1 * a 3 +
      a 0 * a 2 * a 3 + a 1 * a 2 * a 3 ∈ O
    exact O.add_mem (O.add_mem (O.add_mem h012 h013) h023) h123
  · change a 0 * a 1 * a 2 * a 3 ∈ O
    exact O.mul_mem h012 h3

end TotallyRealH10.Sec7_NativeIntegerP0
