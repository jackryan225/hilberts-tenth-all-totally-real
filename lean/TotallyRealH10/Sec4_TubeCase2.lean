import TotallyRealH10.ExternalInputs
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Degree.Lemmas

set_option autoImplicit false

/-!
# Height tube, Case 2 (`√3 ∈ K`), and the uniform two-case tube

This file isolates the two-prime rational tube used when `√3 ∈ K`.  The
external height-tube theorem is Jaswal Theorem 10.2.  We also combine Jaswal
Theorems 1.6 and 10.2 into a single uniform height tube for every totally real
field `K`, according to the value of `K.hasSqrtThree`.
-/

namespace TotallyRealH10.Sec4_TubeCase2

open Polynomial

/-- Jaswal v2, Theorem 10.2, chosen as a height tube in Case 2. -/
noncomputable def heightTubeOfSqrtThree (K : TotallyRealField)
    (hGen : GenuineTotallyReal K) (h : K.hasSqrtThree = true) : HeightTube K :=
  Classical.choice (jaswal_v2_thm_10_2 K hGen h)

/-- Jaswal v2, Theorem 1.6, chosen as a height tube in Case 1. -/
noncomputable def heightTubeOfNoSqrtThree (K : TotallyRealField)
    (hGen : GenuineTotallyReal K) (h : K.hasSqrtThree = false) : HeightTube K :=
  Classical.choice (jaswal_v2_thm_1_6 K hGen h)

/-- The Case-2 height tube: `√3 ∈ K`. -/
theorem case2_heightTube_nonempty (K : TotallyRealField)
    (hGen : GenuineTotallyReal K) (h : K.hasSqrtThree = true) : Nonempty (HeightTube K) :=
  jaswal_v2_thm_10_2 K hGen h

/-- The two cases of Jaswal's height theorem cover every genuine totally real field,
according to whether `√3 ∈ K` or `√3 ∉ K`. -/
theorem uniform_heightTube_nonempty (K : TotallyRealField)
    (hGen : GenuineTotallyReal K) : Nonempty (HeightTube K) := by
  cases h : K.hasSqrtThree
  · exact jaswal_v2_thm_1_6 K hGen h
  · exact jaswal_v2_thm_10_2 K hGen h

/-- A uniform choice of height tube, valid in both the `√3 ∉ K` and
`√3 ∈ K` cases. -/
noncomputable def uniformHeightTube (K : TotallyRealField)
    (hGen : GenuineTotallyReal K) : HeightTube K :=
  Classical.choice (uniform_heightTube_nonempty K hGen)

/-! ## The rational two-prime tube in Case 2

The data consist of the two distinct rational primes `q`, `q'`, a positive
rational parameter `Q ≥ 7`, and six finite contact values in `(-1,1)`.  These
are exactly the objects appearing in the root set

`Θ = {0,-1} ∪ { Q/(γ-1) : γ finite contact }`.
-/

/-- The numerical data of the two-prime tube in Case 2. -/
structure TwoPrimeTubeData where
  q : ℕ
  q_prime : Nat.Prime q
  q' : ℕ
  q'_prime : Nat.Prime q'
  q_ne_q' : q ≠ q'
  Q : ℚ
  Q_ge_seven : (7 : ℚ) ≤ Q
  contact : Fin 6 → ℚ
  contact_mem : ∀ i : Fin 6, -1 < contact i ∧ contact i < 1
  contact_injective : Function.Injective contact

namespace TwoPrimeTubeData

variable (D : TwoPrimeTubeData)

/-- The six finite-contact roots `Q/(γ-1)`. -/
def root (i : Fin 6) : ℚ :=
  D.Q / (D.contact i - 1)

/-- The rational root set `Θ = {0,-1} ∪ {Q/(γ-1)}`. -/
def Theta : Finset ℚ :=
  insert 0 (insert (-1) ((Finset.univ : Finset (Fin 6)).image D.root))

/-- The monic polynomial `G(X) = ∏_{θ∈Θ} (X-θ)`. -/
noncomputable def G : Polynomial ℚ :=
  D.Theta.prod (fun θ => Polynomial.X - Polynomial.C θ)

theorem Q_pos : (0 : ℚ) < D.Q := by
  linarith [D.Q_ge_seven]

theorem Q_ne_zero : D.Q ≠ 0 := ne_of_gt D.Q_pos

/-- Each contact root is strictly below `-1`. -/
theorem root_lt_neg_one (i : Fin 6) : D.root i < -1 := by
  have hγ_low : (-1 : ℚ) < D.contact i := (D.contact_mem i).1
  have hγ_high : D.contact i < (1 : ℚ) := (D.contact_mem i).2
  have hpos : (0 : ℚ) < 1 - D.contact i := by linarith
  have hquot : (1 : ℚ) < D.Q / (1 - D.contact i) := by
    rw [lt_div_iff₀ hpos]
    linarith [D.Q_ge_seven]
  have hneg : D.contact i - 1 = -(1 - D.contact i) := by ring
  rw [root, hneg, div_neg]
  linarith

/-- The six roots are pairwise distinct because the contacts are. -/
theorem root_injective : Function.Injective D.root := by
  intro i j hij
  apply D.contact_injective
  have hi : D.contact i - 1 ≠ 0 := by
    have := (D.contact_mem i).2
    linarith
  have hj : D.contact j - 1 ≠ 0 := by
    have := (D.contact_mem j).2
    linarith
  have h' : D.Q * (D.contact j - 1) = D.Q * (D.contact i - 1) :=
    (div_eq_div_iff hi hj).mp hij
  have hcancel : D.contact j - 1 = D.contact i - 1 :=
    mul_left_cancel₀ D.Q_ne_zero h'
  linarith

/-- All eight elements of `Θ` are pairwise distinct. -/
theorem Theta_card : D.Theta.card = 8 := by
  let roots : Finset ℚ := (Finset.univ : Finset (Fin 6)).image D.root
  have hroot_lt : ∀ i : Fin 6, D.root i < -1 := D.root_lt_neg_one
  have hnot_neg : (-1 : ℚ) ∉ roots := by
    intro h
    rcases Finset.mem_image.mp h with ⟨i, -, hi⟩
    have := hroot_lt i
    linarith
  have hnot_zero : (0 : ℚ) ∉ roots := by
    intro h
    rcases Finset.mem_image.mp h with ⟨i, -, hi⟩
    have := hroot_lt i
    linarith
  have hnot_zero_insert : (0 : ℚ) ∉ insert (-1) roots := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by norm_num, hnot_zero⟩
  have hcard_roots : roots.card = 6 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i _ j _ hij
      exact D.root_injective hij
  rw [Theta, Finset.card_insert_of_notMem hnot_zero_insert,
    Finset.card_insert_of_notMem hnot_neg, hcard_roots]

/-- `G` is monic. -/
theorem G_monic : D.G.Monic := by
  rw [G]
  apply Polynomial.monic_prod_of_monic
  intro θ hθ
  exact Polynomial.monic_X_sub_C θ

/-- `G` has degree `8`, as required for the valuation-parity argument. -/
theorem G_natDegree : D.G.natDegree = 8 := by
  rw [G]
  have hmono : ∀ θ ∈ D.Theta,
      (Polynomial.X - Polynomial.C θ : Polynomial ℚ).Monic :=
    fun θ _ => Polynomial.monic_X_sub_C θ
  rw [Polynomial.natDegree_prod_of_monic D.Theta
    (fun θ => (Polynomial.X - Polynomial.C θ : Polynomial ℚ)) hmono]
  simp [D.Theta_card]

/-- The roots of `G` are exactly the elements of `Θ`. -/
theorem G_eval_eq_zero_iff (x : ℚ) :
    D.G.eval x = 0 ↔ x ∈ D.Theta := by
  simp only [G, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a, ha, hxa⟩
    rw [sub_eq_zero] at hxa
    rwa [hxa]
  · intro hx
    exact ⟨x, hx, sub_self x⟩

/-- Every element of `Θ` is a root of `G`. -/
theorem G_eval_root_eq_zero (θ : ℚ) (hθ : θ ∈ D.Theta) :
    D.G.eval θ = 0 :=
  (D.G_eval_eq_zero_iff θ).2 hθ

/-- A rational parameter `ξ > 2Q` is not a root of `G`. -/
theorem G_eval_ne_zero_of_gt_two_Q (ξ : ℚ) (hξ : 2 * D.Q < ξ) :
    D.G.eval ξ ≠ 0 := by
  intro hzero
  have hmem : ξ ∈ D.Theta := (D.G_eval_eq_zero_iff ξ).1 hzero
  simp only [Theta, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and] at hmem
  rcases hmem with hξ0 | hξneg | ⟨i, hi⟩
  · linarith [D.Q_ge_seven, hξ, hξ0]
  · linarith [D.Q_ge_seven, hξ, hξneg]
  · have hlt := D.root_lt_neg_one i
    linarith [D.Q_ge_seven, hξ, hlt, hi]

/-- The rational localization condition `r ∈ ℤ_(p)`, expressed by saying that
the reduced denominator of `r` is not divisible by `p`. -/
def RatIntegralAt (p : ℕ) (r : ℚ) : Prop :=
  ¬ (p ∣ r.den)

/-- The rational two-prime tube condition.  The condition `1/ξ ∈ ℤ_(q) ∩ ℤ_(q')`
is exactly `¬ q ∣ ξ.num` and `¬ q' ∣ ξ.num`; the root condition is `G(ξ) ≠ 0`. -/
def rationalTube (ξ : ℚ) : Prop :=
  2 * D.Q < ξ ∧ RatIntegralAt D.q ξ⁻¹ ∧
    RatIntegralAt D.q' ξ⁻¹ ∧ D.G.eval ξ ≠ 0

theorem rationalTube_gt (ξ : ℚ) (h : D.rationalTube ξ) :
    2 * D.Q < ξ := h.1

theorem rationalTube_local_q (ξ : ℚ) (h : D.rationalTube ξ) :
    RatIntegralAt D.q ξ⁻¹ := h.2.1

theorem rationalTube_local_q' (ξ : ℚ) (h : D.rationalTube ξ) :
    RatIntegralAt D.q' ξ⁻¹ := h.2.2.1

theorem rationalTube_G_ne_zero (ξ : ℚ) (h : D.rationalTube ξ) :
    D.G.eval ξ ≠ 0 := h.2.2.2

/-- If `ξ > 2Q`, the final root-avoidance condition is automatic.  This is the
"conversely" direction in the excerpt: the only genuine rational conditions are
the size and semilocal integrality conditions. -/
theorem rationalTube_of_gt_and_local (ξ : ℚ) (hξ : 2 * D.Q < ξ)
    (hq : RatIntegralAt D.q ξ⁻¹)
    (hq' : RatIntegralAt D.q' ξ⁻¹) :
    D.rationalTube ξ :=
  ⟨hξ, hq, hq', D.G_eval_ne_zero_of_gt_two_Q ξ hξ⟩

/-- The distinguished element `z = 1 + Q/ξ` in `K`. -/
def z (K : TotallyRealField) (ξ : ℚ) : K.carrier :=
  algebraMap ℚ K.carrier (1 + D.Q / ξ)

/-- The defining algebraic identity for `z`. -/
theorem z_eq_one_add (K : TotallyRealField) (ξ : ℚ) :
    D.z K ξ = 1 + algebraMap ℚ K.carrier (D.Q / ξ) := by
  rw [z, map_add, map_one]

/-- The substantive identity used in the valuation computation:
`z - 1 = Q/ξ`. -/
theorem z_sub_one (K : TotallyRealField) (ξ : ℚ) :
    D.z K ξ - 1 = algebraMap ℚ K.carrier (D.Q / ξ) := by
  rw [z, map_add, map_one]
  ring

/-- The valuation statement at all places above `q` and `q'`.  It is separated
from the rational conditions because the shared field structure records the
valuation only abstractly.  The identity `z - 1 = Q/ξ` reduces the statement to
the valuation of the rational contact term `Q/ξ`. -/
theorem valuation_at_two_primes (K : TotallyRealField) (ξ : ℚ)
    (hval : ∀ w : K.Place,
      K.ratPrime w = D.q ∨ K.ratPrime w = D.q' →
        1 ≤ K.val w (algebraMap ℚ K.carrier (D.Q / ξ))) :
    ∀ w : K.Place,
      K.ratPrime w = D.q ∨ K.ratPrime w = D.q' →
        1 ≤ K.val w (D.z K ξ - 1) := by
  intro w hw
  rw [D.z_sub_one K ξ]
  exact hval w hw

/-- The two-prime tube is compatible with the abstract height tube supplied by
Jaswal Theorem 10.2: the latter already contains a large-rational containment
property at all sufficiently large rationals. -/
theorem contains_large_rat_of_heightTube (K : TotallyRealField) (H : HeightTube K) :
    ∃ M : ℕ, 2 * H.pullbackQ ≤ M ∧
      ∀ q : ℚ, (M : ℚ) < q →
        (∀ w ∈ H.integralityPlaces, 0 ≤ K.val w (algebraMap ℚ K.carrier q⁻¹)) →
        H.inTube (algebraMap ℚ K.carrier q) :=
  H.contains_large_rat

end TwoPrimeTubeData

end TotallyRealH10.Sec4_TubeCase2
