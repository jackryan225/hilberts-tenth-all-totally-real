import TotallyRealH10.ExternalInputs
import Mathlib.Tactic

set_option autoImplicit false

open scoped BigOperators

namespace TotallyRealH10.Sec6_TruncatedLog

/-! ## Integer-valued valuations and the relative truncation bound

This file formalizes the algebraic heart of Lemma (Relative truncation bound)
for the formal logarithm of the cubic curve `y(y+B) = x^3`.  The analytic
construction of the formal logarithm is represented by its coefficient
sequence `ω`; the truncation `f_e` is the polynomial
`t + ∑_{j=2}^e (ω_{j-1}/j) t^j`.  The paper's valuation computation is then
proved from the nonarchimedean axioms and the arithmetic bound on the
`p`-adic valuation of the denominators.

We also expose the formal guards used in the single-shift squaring predicate
`Sq(P₁, P₂)`: the identity branch, the non-identity branch, the `8m` triples of
the squaring test, and the resulting non-vanishing requirements. -/

section Valuation

variable {K : Type*} [Field K] [CharZero K]

/-- Integer-valued nonarchimedean valuation on a characteristic-zero field.
The value `v 0` is set to `0` by convention; all statements below either
concern nonzero elements or use the predicate `VGe`, which treats `0` as
having infinite valuation. -/
structure IntValuation (K : Type*) [Field K] [CharZero K] where
  v : K → ℤ
  map_zero : v 0 = 0
  map_one : v 1 = 0
  map_neg : ∀ x : K, v (-x) = v x
  map_inv : ∀ x : K, x ≠ 0 → v x⁻¹ = - v x
  map_mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  map_add_min : ∀ x y : K, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
    min (v x) (v y) ≤ v (x + y)
  map_add_eq_of_lt : ∀ x y : K, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
    v x < v y → v (x + y) = v x

namespace IntValuation

/-- `V.VGe n x` means that `x` vanishes to order at least `n`, with `0`
regarded as having infinite valuation. -/
def VGe (V : IntValuation K) (n : ℤ) (x : K) : Prop :=
  x = 0 ∨ n ≤ V.v x

lemma vge_zero (V : IntValuation K) (n : ℤ) : V.VGe n 0 :=
  Or.inl rfl

lemma vge_mono (V : IntValuation K) {n m : ℤ} {x : K}
    (h : V.VGe n x) (hnm : m ≤ n) : V.VGe m x := by
  rcases h with hx | hx
  · exact Or.inl hx
  · exact Or.inr (le_trans hnm hx)

lemma vge_neg (V : IntValuation K) {n : ℤ} {x : K}
    (h : V.VGe n x) : V.VGe n (-x) := by
  rcases h with hx | hx
  · subst x
    exact Or.inl (by simp)
  · exact Or.inr (by
      rw [V.map_neg]
      exact hx)

lemma vge_add (V : IntValuation K) {n m : ℤ} {x y : K}
    (hx : V.VGe n x) (hy : V.VGe m y) : V.VGe (min n m) (x + y) := by
  by_cases hsum : x + y = 0
  · exact Or.inl hsum
  · by_cases hx0 : x = 0
    · subst x
      rw [zero_add] at hsum ⊢
      rcases hy with hy0 | hyv
      · exact absurd hy0 hsum
      · exact Or.inr (le_trans (min_le_right n m) hyv)
    · by_cases hy0 : y = 0
      · subst y
        rw [add_zero] at hsum ⊢
        rcases hx with hx0' | hxv
        · exact absurd hx0' hx0
        · exact Or.inr (le_trans (min_le_left n m) hxv)
      · rcases hx with hx0' | hxv
        · exact absurd hx0' hx0
        · rcases hy with hy0' | hyv
          · exact absurd hy0' hy0
          · exact Or.inr
              (le_trans (min_le_min hxv hyv)
                (V.map_add_min x y hx0 hy0 hsum))

lemma vge_mul (V : IntValuation K) {n m : ℤ} {x y : K}
    (hx : V.VGe n x) (hy : V.VGe m y) : V.VGe (n + m) (x * y) := by
  by_cases hx0 : x = 0
  · subst x
    exact Or.inl (by simp)
  · by_cases hy0 : y = 0
    · subst y
      exact Or.inl (by simp)
    · rcases hx with hx' | hxv
      · exact absurd hx' hx0
      · rcases hy with hy' | hyv
        · exact absurd hy' hy0
        · exact Or.inr (by
            rw [V.map_mul x y hx0 hy0]
            exact add_le_add hxv hyv)

lemma vge_pow (V : IntValuation K) {n : ℤ} {x : K}
    (h : V.VGe n x) (k : ℕ) : V.VGe ((k : ℤ) * n) (x ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact Or.inr (by simp [V.map_one])
  | succ k ih =>
    rw [pow_succ]
    have hmul := V.vge_mul ih h
    have hcast : ((k + 1 : ℕ) : ℤ) * n = (k : ℤ) * n + n := by
      push_cast
      ring
    rw [hcast]
    exact hmul

lemma vge_div (V : IntValuation K) {n m : ℤ} {x y : K}
    (hx : V.VGe n x) (hy : y ≠ 0) (hyv : V.v y = m) :
    V.VGe (n - m) (x / y) := by
  by_cases hx0 : x = 0
  · subst x
    exact Or.inl (by simp)
  · rcases hx with hx' | hxv
    · exact absurd hx' hx0
    · have hinv : V.VGe (-m) y⁻¹ := by
        refine Or.inr ?_
        simp [V.map_inv y hy, hyv]
      have hmul : V.VGe (n + -m) (x * y⁻¹) :=
        V.vge_mul (Or.inr hxv) hinv
      simpa [div_eq_mul_inv, sub_eq_add_neg] using hmul

lemma vge_sum (V : IntValuation K) {ι : Type*} (s : Finset ι)
    (f : ι → K) (n : ℤ)
    (h : ∀ i ∈ s, V.VGe n (f i)) : V.VGe n (Finset.sum s f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using V.vge_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hmin := V.vge_add ha' hs'
    simpa using hmin

end IntValuation

/-- The degree-`e` truncation of the formal logarithm:
`f_e(t) = t + ∑_{j=2}^e c_j t^j`. -/
def truncLog (c : ℕ → K) (e : ℕ) (t : K) : K :=
  t + Finset.sum (Finset.Icc 2 e) (fun j => c j * t ^ j)

/-- The finite tail of the logarithm beyond degree `e`:
`∑_{j=e+1}^N c_j t^j`. -/
def tail (c : ℕ → K) (e N : ℕ) (t : K) : K :=
  Finset.sum (Finset.Icc (e + 1) N) (fun j => c j * t ^ j)

/-- The coefficient sequence `c_j = ω_{j-1}/j` of the formal logarithm. -/
def seriesCoeff (ω : ℕ → K) (j : ℕ) : K :=
  ω (j - 1) / (j : K)

/-- The leading term `t` of the truncation dominates the sum of the remaining
terms `∑_{j=2}^e c_j t^j`, provided the coefficients are integral and
`v(t) = k ≥ 1`.  Consequently `v(f_e(t)) = k`. -/
theorem truncLog_valuation (V : IntValuation K) (c : ℕ → K) (e : ℕ)
    (t : K) (k : ℤ)
    (ht : t ≠ 0) (hvt : V.v t = k) (hk : 1 ≤ k)
    (hc : ∀ j, 2 ≤ j → j ≤ e → V.VGe 0 (c j)) :
    V.v (truncLog c e t) = k := by
  let R : K := truncLog c e t - t
  have hR : V.VGe (k + 1) R := by
    have hsum : V.VGe (k + 1)
        (Finset.sum (Finset.Icc 2 e) (fun j => c j * t ^ j)) := by
      apply V.vge_sum
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hcj : V.VGe 0 (c j) := hc j hj.1 hj.2
      have htj : V.VGe ((j : ℤ) * k) (t ^ j) := by
        have htge : V.VGe k t := Or.inr (by omega)
        exact V.vge_pow htge j
      have hmul : V.VGe (0 + (j : ℤ) * k) (c j * t ^ j) :=
        V.vge_mul hcj htj
      have hle : k + 1 ≤ (j : ℤ) * k := by
        have hj2 : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj.1
        have hk0 : (0 : ℤ) ≤ k := by omega
        have h2 : (2 : ℤ) * k ≤ (j : ℤ) * k :=
          mul_le_mul_of_nonneg_right hj2 hk0
        have h3 : k + 1 ≤ (2 : ℤ) * k := by omega
        exact le_trans h3 h2
      exact V.vge_mono (by simpa using hmul) hle
    simpa [R, truncLog] using hsum
  by_cases hR0 : R = 0
  · have hFt : truncLog c e t = t := by
      have h1 : t + R = t := by simp [hR0]
      simpa [R, truncLog] using h1
    rw [hFt]
    exact hvt
  · have hRne : R ≠ 0 := hR0
    rcases hR with hRz | hRv
    · exact absurd hRz hRne
    · have hlt : V.v t < V.v R := by
        rw [hvt]
        omega
      have hsum_ne : t + R ≠ 0 := by
        intro hzero
        have hRneg : R = -t := by
          rw [eq_neg_iff_add_eq_zero]
          rwa [add_comm]
        have hvv : V.v R = V.v t := by
          simp [hRneg, V.map_neg]
        omega
      have hval := V.map_add_eq_of_lt t R ht hRne hsum_ne hlt
      simpa [R, truncLog, hvt] using hval

/-- The tail `∑_{j=e+1}^N c_j t^j` has valuation at least `k + e`, where
`v(t) = k`.  The hypothesis `hd` is exactly the arithmetic bound
`v_p(j) ≤ j - 1 - e` used in the paper. -/
theorem tail_valuation (V : IntValuation K) (c : ℕ → K) (e N : ℕ)
    (t : K) (k : ℤ) (d : ℕ → ℕ)
    (hvt : V.v t = k) (hk : 1 ≤ k)
    (hcoeff : ∀ j, e + 1 ≤ j → j ≤ N → V.VGe (-(d j : ℤ)) (c j))
    (hd : ∀ j, e + 1 ≤ j → j ≤ N →
      (d j : ℤ) ≤ (j : ℤ) - 1 - (e : ℤ)) :
    V.VGe (k + (e : ℤ)) (tail c e N t) := by
  change V.VGe (k + (e : ℤ))
    (Finset.sum (Finset.Icc (e + 1) N) (fun j => c j * t ^ j))
  apply V.vge_sum
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hcj := hcoeff j hj.1 hj.2
  have htge : V.VGe k t := Or.inr (by omega)
  have htj : V.VGe ((j : ℤ) * k) (t ^ j) := V.vge_pow htge j
  have hmul : V.VGe (-(d j : ℤ) + (j : ℤ) * k) (c j * t ^ j) :=
    V.vge_mul hcj htj
  have hdj := hd j hj.1 hj.2
  have hle : k + (e : ℤ) ≤ -(d j : ℤ) + (j : ℤ) * k := by
    have hj_ge : (d j : ℤ) + (e : ℤ) + 1 ≤ (j : ℤ) := by
      omega
    have hk0 : (0 : ℤ) ≤ k := by omega
    have hmul' : ((d j : ℤ) + (e : ℤ) + 1) * k ≤ (j : ℤ) * k :=
      mul_le_mul_of_nonneg_right hj_ge hk0
    have hde : (0 : ℤ) ≤ (d j : ℤ) + (e : ℤ) := by
      have hd0 : (0 : ℤ) ≤ (d j : ℤ) := by
        exact_mod_cast Nat.zero_le (d j)
      have he0 : (0 : ℤ) ≤ (e : ℤ) := by
        exact_mod_cast Nat.zero_le e
      omega
    have hde_k : (d j : ℤ) + (e : ℤ) ≤
        ((d j : ℤ) + (e : ℤ)) * k := by
      have := mul_le_mul_of_nonneg_left hk hde
      simpa using this
    have hstep : (d j : ℤ) + (e : ℤ) + k ≤
        ((d j : ℤ) + (e : ℤ) + 1) * k := by
      have h' : ((d j : ℤ) + (e : ℤ)) + k ≤
          ((d j : ℤ) + (e : ℤ)) * k + k :=
        add_le_add_left hde_k k
      calc
        (d j : ℤ) + (e : ℤ) + k =
            ((d j : ℤ) + (e : ℤ)) + k := by ring
        _ ≤ ((d j : ℤ) + (e : ℤ)) * k + k := h'
        _ = ((d j : ℤ) + (e : ℤ) + 1) * k := by ring
    have htarget : (d j : ℤ) + (e : ℤ) + k ≤ (j : ℤ) * k :=
      le_trans hstep hmul'
    linarith
  exact V.vge_mono (by simpa using hmul) hle

/-- Relative truncation bound in its clean form: if the logarithm is the
truncation plus a tail of valuation at least `k + e`, then it factors as
`f_e(t)(1 + ε)` with `v(ε) ≥ e`. -/
theorem relative_truncation_bound_of_tail
    (V : IntValuation K) (c : ℕ → K) (e : ℕ) (t L T : K) (k : ℤ)
    (ht : t ≠ 0) (hvt : V.v t = k) (hk : 1 ≤ k)
    (hc : ∀ j, 2 ≤ j → j ≤ e → V.VGe 0 (c j))
    (hT : V.VGe (k + (e : ℤ)) T)
    (hL : L = truncLog c e t + T) :
    ∃ ε : K, L = truncLog c e t * (1 + ε) ∧ V.VGe (e : ℤ) ε := by
  let F : K := truncLog c e t
  have hFv : V.v F = k :=
    truncLog_valuation V c e t k ht hvt hk hc
  have hFne : F ≠ 0 := by
    intro hF0
    rw [hF0, V.map_zero] at hFv
    omega
  have hEps : V.VGe ((k + (e : ℤ)) - k) (T / F) :=
    V.vge_div hT hFne hFv
  have hbound : (k + (e : ℤ)) - k = (e : ℤ) := by ring
  have hEps' : V.VGe (e : ℤ) (T / F) := by
    rw [hbound] at hEps
    exact hEps
  refine ⟨T / F, ?_, hEps'⟩
  rw [hL]
  change F + T = F * (1 + T / F)
  field_simp [hFne]

/-! ### The elementary arithmetic bound on `p`-adic denominators -/

lemma mul_le_pow (p d : ℕ) (hp : 2 ≤ p) (hd : 1 ≤ d) :
    p * d ≤ p ^ d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  clear hd
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : n + 2 ≤ p * (n + 1) := by
      nlinarith [hp, Nat.zero_le n]
    have h2 : p * (n + 2) ≤ p * (p * (n + 1)) :=
      Nat.mul_le_mul_left p h1
    have h3 : p * (p * (n + 1)) ≤ p * p ^ (n + 1) :=
      Nat.mul_le_mul_left p ih
    have h4 : p * p ^ (n + 1) = p ^ (n + 2) := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
      ring
    calc
      p * (n + 2) ≤ p * (p * (n + 1)) := h2
      _ ≤ p * p ^ (n + 1) := h3
      _ = p ^ (n + 2) := h4

lemma pow_ge_add (p d : ℕ) (hp : 2 ≤ p) (hd : 1 ≤ d) :
    d + p - 1 ≤ p ^ d := by
  have h1 : d + p - 1 ≤ p * d := by
    have hp1 : 1 ≤ p := by omega
    have hle : p - 1 ≤ (p - 1) * d := by
      have := Nat.mul_le_mul_left (p - 1) hd
      simpa using this
    have h2 : d + (p - 1) ≤ d + (p - 1) * d :=
      add_le_add_right hle d
    have h3 : d + (p - 1) = d + p - 1 := by omega
    have h4 : d + (p - 1) * d = p * d := by
      calc
        d + (p - 1) * d = (p - 1) * d + d := by rw [add_comm]
        _ = (p - 1) * d + 1 * d := by rw [one_mul]
        _ = ((p - 1) + 1) * d := by rw [Nat.add_mul]
        _ = p * d := by rw [Nat.sub_add_cancel hp1]
    calc
      d + p - 1 = d + (p - 1) := h3.symm
      _ ≤ d + (p - 1) * d := h2
      _ = p * d := h4
  exact le_trans h1 (mul_le_pow p d hp hd)

/-- If `p` is prime, `e + 1 < p`, `e + 1 ≤ j`, and `p^d ∣ j`, then
`d ≤ j - 1 - e`.  This is the precise arithmetic inequality used in the
truncation estimate. -/
lemma padic_exponent_bound (p e j d : ℕ)
    (hp : Nat.Prime p) (hpe : e + 1 < p) (hj : e + 1 ≤ j)
    (hdvd : p ^ d ∣ j) : d ≤ j - 1 - e := by
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hd0 : d = 0
  · subst d
    omega
  · have hd1 : 1 ≤ d := by omega
    have hjpos : 0 < j := by omega
    have hpow_le : p ^ d ≤ j := Nat.le_of_dvd hjpos hdvd
    have hge : d + p - 1 ≤ p ^ d := pow_ge_add p d hp2 hd1
    have hle1 : d + p - 1 ≤ j := le_trans hge hpow_le
    have he_le : e ≤ p - 2 := by omega
    omega

lemma padic_exponent_bound_int (p e j d : ℕ)
    (hp : Nat.Prime p) (hpe : e + 1 < p) (hj : e + 1 ≤ j)
    (hdvd : p ^ d ∣ j) :
    (d : ℤ) ≤ (j : ℤ) - 1 - (e : ℤ) := by
  have h := padic_exponent_bound p e j d hp hpe hj hdvd
  have h' : (d : ℤ) ≤ ((j - 1 - e : ℕ) : ℤ) := by
    exact_mod_cast h
  have hcast : ((j - 1 - e : ℕ) : ℤ) = (j : ℤ) - 1 - (e : ℤ) := by
    omega
  linarith

/-! ### The series form of the relative truncation bound -/

/-- Relative truncation bound for the formal series
`ω_{j-1}/j`.  The hypotheses `hden` and `hdvd` encode the standard
normalization of the `p`-adic valuation (`v(j) = v_p(j)`); the arithmetic
lemma above supplies the required bound on `v_p(j)`. -/
theorem relative_truncation_bound
    (V : IntValuation K) (ω : ℕ → K) (p e N : ℕ)
    (t L : K) (k : ℤ) (d : ℕ → ℕ)
    (hp : Nat.Prime p) (hpe : e + 1 < p)
    (ht : t ≠ 0) (hvt : V.v t = k) (hk : 1 ≤ k)
    (hω : ∀ i, V.VGe 0 (ω i))
    (hden_small : ∀ j, 2 ≤ j → j ≤ e → V.v (j : K) = 0)
    (hden : ∀ j, e + 1 ≤ j → j ≤ N → V.v (j : K) = (d j : ℤ))
    (hdvd : ∀ j, e + 1 ≤ j → j ≤ N → p ^ (d j) ∣ j)
    (hL : L = truncLog (seriesCoeff ω) e t + tail (seriesCoeff ω) e N t) :
    ∃ ε : K,
      L = truncLog (seriesCoeff ω) e t * (1 + ε) ∧
        V.VGe (e : ℤ) ε := by
  let c : ℕ → K := seriesCoeff ω
  have hc : ∀ j, 2 ≤ j → j ≤ e → V.VGe 0 (c j) := by
    intro j hj2 hje
    have hjpos : 0 < j := by omega
    have hjne : (j : K) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hjpos)
    have hcj := V.vge_div (hω (j - 1)) hjne (hden_small j hj2 hje)
    simpa [c, seriesCoeff, sub_eq_add_neg] using hcj
  have hcoeff : ∀ j, e + 1 ≤ j → j ≤ N →
      V.VGe (-(d j : ℤ)) (c j) := by
    intro j hj1 hj2
    have hjpos : 0 < j := by omega
    have hjne : (j : K) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hjpos)
    have hcj := V.vge_div (hω (j - 1)) hjne (hden j hj1 hj2)
    simpa [c, seriesCoeff, sub_eq_add_neg] using hcj
  have hd : ∀ j, e + 1 ≤ j → j ≤ N →
      (d j : ℤ) ≤ (j : ℤ) - 1 - (e : ℤ) := by
    intro j hj1 hj2
    exact padic_exponent_bound_int p e j (d j) hp hpe hj1 (hdvd j hj1 hj2)
  exact relative_truncation_bound_of_tail V c e t L (tail c e N t) k
    ht hvt hk hc
    (tail_valuation V c e N t k d hvt hk hcoeff hd) hL

/-- The identical statement for the conjugate series `f_e^σ` and
`log_{Ê^σ}`. -/
theorem relative_truncation_bound_sigma
    (V : IntValuation K) (ωσ : ℕ → K) (p e N : ℕ)
    (tσ Lσ : K) (kσ : ℤ) (dσ : ℕ → ℕ)
    (hp : Nat.Prime p) (hpe : e + 1 < p)
    (htσ : tσ ≠ 0) (hvtσ : V.v tσ = kσ) (hkσ : 1 ≤ kσ)
    (hωσ : ∀ i, V.VGe 0 (ωσ i))
    (hden_smallσ : ∀ j, 2 ≤ j → j ≤ e → V.v (j : K) = 0)
    (hdenσ : ∀ j, e + 1 ≤ j → j ≤ N → V.v (j : K) = (dσ j : ℤ))
    (hdvdσ : ∀ j, e + 1 ≤ j → j ≤ N → p ^ (dσ j) ∣ j)
    (hLσ : Lσ =
      truncLog (seriesCoeff ωσ) e tσ + tail (seriesCoeff ωσ) e N tσ) :
    ∃ εσ : K,
      Lσ = truncLog (seriesCoeff ωσ) e tσ * (1 + εσ) ∧
        V.VGe (e : ℤ) εσ :=
  relative_truncation_bound V ωσ p e N tσ Lσ kσ dσ
    hp hpe htσ hvtσ hkσ hωσ hden_smallσ hdenσ hdvdσ hLσ

end Valuation

/-! ## Formal guards for the squaring predicate `Sq(P₁, P₂)` -/

section SquaringGuards

variable {Λ : Type*}

/-- The identity branch of the squaring predicate: both arguments are `O`. -/
def IdentityBranch (O : Λ) (P1 P2 : Λ) : Prop :=
  P1 = O ∧ P2 = O

/-- The mandatory non-vanishing guards in the non-identity branch. -/
def NonidentityGuards (O : Λ) (P1 P2 : Λ) : Prop :=
  P1 ≠ O ∧ P2 ≠ O

/-- The existential squaring predicate is the disjunction of the identity
branch and the guarded non-identity branch, the latter containing the
single-shift test. -/
def Sq (O : Λ) (nonid : Λ → Λ → Prop) (P1 P2 : Λ) : Prop :=
  IdentityBranch O P1 P2 ∨ (NonidentityGuards O P1 P2 ∧ nonid P1 P2)

lemma sq_identity (O : Λ) (nonid : Λ → Λ → Prop) : Sq O nonid O O :=
  Or.inl ⟨rfl, rfl⟩

/-- The two branches of `Sq` are exactly the identity case and the
non-identity case; in particular the arguments are never mixed. -/
lemma sq_guard_cases (O : Λ) (nonid : Λ → Λ → Prop) {P1 P2 : Λ}
    (h : Sq O nonid P1 P2) :
    (P1 = O ∧ P2 = O) ∨ (P1 ≠ O ∧ P2 ≠ O) := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr h.1

lemma sq_nonidentity_of_guard (O : Λ) (nonid : Λ → Λ → Prop) {P1 P2 : Λ}
    (h1 : P1 ≠ O) (h2 : P2 ≠ O) (hn : nonid P1 P2) :
    Sq O nonid P1 P2 :=
  Or.inr ⟨⟨h1, h2⟩, hn⟩

/-- The index type of the `1 + 2m` shifts `ξ₀` and `ξ₀ + c_{j,ι}`. -/
abbrev ShiftIndex (m : ℕ) := Fin (1 + 2 * m)

lemma shiftIndex_card (m : ℕ) :
    Fintype.card (ShiftIndex m) = 1 + 2 * m := by
  change Fintype.card (Fin (1 + 2 * m)) = 1 + 2 * m
  simp

variable [AddCommGroup Λ]

/-- The points `V_{i,j} = [3]P_j - U_{i,j}` occurring in the squaring test. -/
def Vpoint (m : ℕ) (P : Fin 3 → Λ) (U : Fin (8 * m) → Fin 3 → Λ)
    (i : Fin (8 * m)) (j : Fin 3) : Λ :=
  (3 : ℤ) • P j - U i j

/-- The formal guards of the single-shift squaring test: among the `8m`
triples, the `U_{i,0}` and `V_{i,0}` are non-zero, and the truncations
`f_e(t_E(U_{i,0}))` and `f_e^σ(t_{E^σ}(σ V_{i,0}))` are non-zero. -/
def SqTest {K : Type*} [Field K] (m : ℕ) (P : Fin 3 → Λ)
    (U : Fin (8 * m) → Fin 3 → Λ)
    (tE tEσ : Λ → K) (f fσ : K → K) : Prop :=
  (∀ i, U i 0 ≠ 0) ∧
  (∀ i, Vpoint m P U i 0 ≠ 0) ∧
  (∀ i, f (tE (U i 0)) ≠ 0) ∧
  (∀ i, fσ (tEσ (Vpoint m P U i 0)) ≠ 0)

/-- Extraction of the non-vanishing guards from `SqTest`. -/
lemma sqTest_guards {K : Type*} [Field K] {m : ℕ} {P : Fin 3 → Λ}
    {U : Fin (8 * m) → Fin 3 → Λ}
    {tE tEσ : Λ → K} {f fσ : K → K}
    (h : SqTest m P U tE tEσ f fσ) :
    (∀ i, U i 0 ≠ 0) ∧ (∀ i, Vpoint m P U i 0 ≠ 0) ∧
      (∀ i, f (tE (U i 0)) ≠ 0) ∧
        (∀ i, fσ (tEσ (Vpoint m P U i 0)) ≠ 0) :=
  h

end SquaringGuards

end TotallyRealH10.Sec6_TruncatedLog
