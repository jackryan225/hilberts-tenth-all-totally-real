import EtaleNorm
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Computability.RE

/-!
# Audited External Inputs (§1.2)

This file declares ONLY the explicitly cited external results from §1.2 of
`paper/totally-real-h10.tex` (Bhargava–Burungale v2 Lemma 2.2,
Jaswal v2 Theorems 1.6 & 10.2, Alpöge–Bhargava–Ho–Shnidman Prop. 3.1,
Daans Thm. 5.1 & Lemma 5.2, Green–Tao Thm. 1.2, Denef–Lipshitz, DPRM,
Schaefer–Fisher 3-isogeny Selmer, CFT/Chebotarev).

Every external number-theoretic input is gated on `GenuineTotallyReal K`, which
binds ALL fields of `TotallyRealField` canonically to a genuine totally real
`NumberField`, its finite places `HeightOneSpectrum (𝒪_K)`, ideal norms
`Ideal.absNorm`, underlying rational primes, normalized discrete valuations
(with `val w 0 = 0`), absolute logarithmic Weil height `genuineWeilHeight`, and
actual odd-contact divisor norm `genuineOddContactNorm`. Denef–Lipshitz is typed
natively over the commutative ring `EisensteinInt` (`ℤ[ω]`).

The standalone `EtaleNorm` engine is completely axiom-free (`[propext,
Classical.choice, Quot.sound]` only). The 20 section modules `Stone1/Sec2_*`
through `Stone1/Sec7_*` formalize the section-by-section algebraic, valuation,
height-descent, formal-logarithm, Pell-unit, and parameter-elimination lemmas
with ZERO `sorry`, ZERO `admit`, and ZERO additional `axiom`s; the end-to-end
assembly constructing `ℤ ↪ K` is proved on paper in §§2–7 of
`paper/totally-real-h10.tex`.
-/

namespace Stone1

open IsDedekindDomain

open Classical in
/-- Canonical absolute logarithmic Weil height `h(x)` on any number field `K`. -/
noncomputable def genuineWeilHeight (K : Type*) [Field K] [NumberField K] (x : K) : ℝ :=
  if hx : x = 0 then 0
  else
    (1 / (Module.finrank ℚ K : ℝ)) *
      ((∑ v : NumberField.InfinitePlace K,
          (if v.IsReal then (1 : ℝ) else 2) * Real.log (max 1 (v x))) +
       ∑ᶠ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
          let valInt : ℤ :=
            -(Multiplicative.toAdd (WithZero.unzero ((w.valuation K).ne_zero_iff.mpr hx)))
          (max (0 : ℤ) (-valInt) : ℝ) * Real.log (Ideal.absNorm w.asIdeal : ℝ))

open Classical in
/-- Canonical odd-contact divisor norm `∏_{w ∉ S, v_w(y) > 0 odd} N(w)` on a number field `K`. -/
noncomputable def genuineOddContactNorm (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K))) (y : K) : ℝ :=
  if hy : y = 0 then 1
  else
    ∏ᶠ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
      let valInt : ℤ :=
        -(Multiplicative.toAdd (WithZero.unzero ((w.valuation K).ne_zero_iff.mpr hy)))
      if w ∉ S ∧ 0 < valInt ∧ Odd valInt then (Ideal.absNorm w.asIdeal : ℝ) else 1

/-- Abstract data for a fixed totally real number field `K` of degree `d ≥ 1`.
Downstream algebraic lemmas operate on this lightweight interface; all external
number-theoretic axioms require `GenuineTotallyReal K`. -/
structure TotallyRealField where
  carrier : Type
  [field : Field carrier]
  [charZero : CharZero carrier]
  deg : ℕ
  deg_pos : 0 < deg
  hasSqrtThree : Bool
  /-- Standard logarithmic Weil height on `K`. -/
  height : carrier → ℝ
  height_nonneg : ∀ x, 0 ≤ height x
  /-- Finite places of `K`. -/
  Place : Type
  normPlace : Place → ℕ
  normPlace_ge_two : ∀ w, 2 ≤ normPlace w
  /-- Normalized discrete valuation `v_w(x)` at finite place `w` (0 at `x = 0` by convention). -/
  val : Place → carrier → ℤ
  /-- Underlying rational prime of a finite place `w`. -/
  ratPrime : Place → ℕ
  ratPrime_prime : ∀ w, Nat.Prime (ratPrime w)
  /-- Product of `N(w)` over places `w` outside `S` where `v_w(y)` is positive and odd. -/
  oddContactNorm : Finset Place → carrier → ℝ
  oddContactNorm_ge_one : ∀ S y, 1 ≤ oddContactNorm S y

attribute [instance] TotallyRealField.field TotallyRealField.charZero

/-- Certification that a `TotallyRealField` record represents a genuine totally real
number field together with its canonical finite places `HeightOneSpectrum (𝒪_K)`,
ideal norms `Ideal.absNorm`, underlying rational primes, normalized discrete valuations
(with `val w 0 = 0`), canonical logarithmic Weil height `genuineWeilHeight`, and
canonical odd-contact divisor norm `genuineOddContactNorm`.

Every field of `K` is canonically pinned, so fabricated or hybrid records are
rejected by Lean's typechecker. -/
structure GenuineTotallyReal (K : TotallyRealField) : Prop where
  isNumberField : NumberField K.carrier
  totallyReal : ∀ v : NumberField.InfinitePlace K.carrier, v.IsReal
  deg_eq : K.deg = Module.finrank ℚ K.carrier
  hasSqrtThree_iff : K.hasSqrtThree = true ↔ ∃ r : K.carrier, r ^ 2 = 3
  /-- `K.height` equals the canonical logarithmic Weil height on ALL elements of `K`. -/
  height_eq_weil :
    letI := isNumberField
    ∀ x : K.carrier, K.height x = genuineWeilHeight K.carrier x
  /-- Normalized valuation at `0` satisfies the documented convention `v_w(0) = 0`. -/
  val_zero : ∀ w : K.Place, K.val w 0 = 0
  /-- Canonical bijection between `K.Place` and `HeightOneSpectrum (𝒪_K)`, pinning
  ideal norms, underlying rational primes, normalized valuations, and `oddContactNorm`. -/
  placeEquiv :
    letI := isNumberField
    ∃ e : K.Place ≃ HeightOneSpectrum (NumberField.RingOfIntegers K.carrier),
      (∀ w : K.Place, K.normPlace w = Ideal.absNorm (e w).asIdeal) ∧
      (∀ w : K.Place, ((K.ratPrime w : ℤ) : NumberField.RingOfIntegers K.carrier) ∈ (e w).asIdeal) ∧
      (∀ (w : K.Place) (x : K.carrier), x ≠ 0 →
        (e w).valuation K.carrier x = WithZero.coe (Multiplicative.ofAdd (-(K.val w x)))) ∧
      (∀ (S : Finset K.Place) (y : K.carrier),
        K.oddContactNorm S y = genuineOddContactNorm K.carrier (S.map e.toEmbedding) y)

/-- Genuine Diophantine (positive-existential polynomial) definability of `P : K → Prop` over a field `K`:
there exists a finite system of polynomials (encoded by `k` equations in `1 + m` variables)
whose solvability in `K^m` characterizes `P x`. -/
def IsDiophantine {K : Type} [Field K] (P : K → Prop) : Prop :=
  ∃ (m k : ℕ) (sys : Fin k → MvPolynomial (Fin (m + 1)) K),
    ∀ x : K, P x ↔ ∃ y : Fin m → K, ∀ i : Fin k, MvPolynomial.eval (Fin.cons x y) (sys i) = 0

/-- Genuine Diophantine definability of a binary relation `R : K → K → Prop` over `K`. -/
def IsDiophantineRel {K : Type} [Field K] (R : K → K → Prop) : Prop :=
  ∃ (m k : ℕ) (sys : Fin k → MvPolynomial (Fin (m + 2)) K),
    ∀ x₁ x₂ : K, R x₁ x₂ ↔
      ∃ y : Fin m → K, ∀ i : Fin k, MvPolynomial.eval (Fin.cons x₁ (Fin.cons x₂ y)) (sys i) = 0

/-- The ring of Eisenstein integers `ℤ[ω]` where `ω = ζ_3` satisfies `ω^2 + ω + 1 = 0`.
Elements are represented uniquely as `re + im · ω` with `re, im : ℤ`. -/
@[ext]
structure EisensteinInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace EisensteinInt

/-- The primitive cube root of unity `ω = ζ_3` in `ℤ[ω]`. -/
def omega : EisensteinInt := ⟨0, 1⟩

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Add EisensteinInt := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg EisensteinInt := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub EisensteinInt := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
instance : IntCast EisensteinInt := ⟨fun n => ⟨n, 0⟩⟩
instance : NatCast EisensteinInt := ⟨fun n => ⟨(n : ℤ), 0⟩⟩

@[simp] lemma zero_re : (0 : EisensteinInt).re = 0 := rfl
@[simp] lemma zero_im : (0 : EisensteinInt).im = 0 := rfl
@[simp] lemma one_re : (1 : EisensteinInt).re = 1 := rfl
@[simp] lemma one_im : (1 : EisensteinInt).im = 0 := rfl
@[simp] lemma add_re (x y : EisensteinInt) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : EisensteinInt) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : EisensteinInt) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : EisensteinInt) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : EisensteinInt) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : EisensteinInt) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : EisensteinInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : EisensteinInt) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : EisensteinInt).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : EisensteinInt).im = 0 := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : EisensteinInt).re = (n : ℤ) := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : EisensteinInt).im = 0 := rfl

instance : CommRing EisensteinInt where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast n := ⟨(n : ℤ), 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by
    ext
    · change Int.negSucc n = -((n + 1 : ℕ) : ℤ)
      omega
    · rfl

lemma omega_sq_add_omega_add_one : omega * omega + omega + 1 = 0 := by
  ext <;> decide

end EisensteinInt

/-- Genuine ring-native positive-existential (Diophantine) definability of a subset
`P : R → Prop` of a commutative ring `R`: a single input `x : R` and witnesses
`y : Fin m → R` evaluated via the ring operations of `R` (NOT separate integer
coordinate projections). -/
def IsRingDiophantine {R : Type} [CommRing R] (P : R → Prop) : Prop :=
  ∃ (m k : ℕ) (sys : Fin k → MvPolynomial (Fin (m + 1)) ℤ),
    ∀ x : R, P x ↔
      ∃ y : Fin m → R, ∀ i : Fin k,
        MvPolynomial.eval₂ (Int.castRingHom R) (Fin.cons x y) (sys i) = 0

open Classical in
/-- Genuine positive relative upper density in the primes (the exact hypothesis of Green–Tao):
`P ⊆ {p | Nat.Prime p}` and there exists `δ > 0` such that `|P ∩ {0,…,N}| ≥ δ · π(N)`
for arbitrarily large `N`. -/
noncomputable def HasPositiveRelativePrimeDensity (P : Set ℕ) : Prop :=
  (∀ p ∈ P, Nat.Prime p) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    δ * (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) ≤
      (((Finset.range (N + 1)).filter (fun n => n ∈ P)).card : ℝ)

/-- Every set of primes with positive relative upper density is infinite. -/
theorem HasPositiveRelativePrimeDensity.infinite {P : Set ℕ}
    (hP : HasPositiveRelativePrimeDensity P) : Set.Infinite P := by
  classical
  rcases hP with ⟨_, δ, hδ, hDens⟩
  rw [Set.infinite_iff_exists_gt]
  intro a
  have hpi_unbdd : ∀ M : ℕ, ∃ N : ℕ, M < ((Finset.range (N + 1)).filter Nat.Prime).card := by
    intro M
    induction M with
    | zero =>
      refine ⟨2, ?_⟩
      have h2 : 2 ∈ (Finset.range 3).filter Nat.Prime := by simp [Nat.prime_two]
      exact Finset.card_pos.mpr ⟨2, h2⟩
    | succ m ih =>
      rcases ih with ⟨N, hN⟩
      obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (N + 1)
      refine ⟨p, ?_⟩
      have hsub : (Finset.range (N + 1)).filter Nat.Prime ⊂ (Finset.range (p + 1)).filter Nat.Prime := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨p, ?_, ?_⟩
          · simp [hp_prime]
          · simp; omega
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
          exact ⟨by omega, hx.2⟩
      exact lt_of_le_of_lt hN (Finset.card_lt_card hsub)
  obtain ⟨M, hM⟩ := exists_nat_gt (((a + 1 : ℕ) : ℝ) / δ)
  obtain ⟨N₁, hN₁⟩ := hpi_unbdd M
  obtain ⟨N, hNge, hcard⟩ := hDens N₁
  have hpi_mono : ((Finset.range (N₁ + 1)).filter Nat.Prime).card ≤
      ((Finset.range (N + 1)).filter Nat.Prime).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  have hlt : ((a + 1 : ℕ) : ℝ) < (((Finset.range (N + 1)).filter (fun n => n ∈ P)).card : ℝ) := by
    have h1 : ((a + 1 : ℕ) : ℝ) / δ < (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) := by
      have hM' : ((M : ℝ)) < (((Finset.range (N₁ + 1)).filter Nat.Prime).card : ℝ) := by
        exact_mod_cast hN₁
      have hmono' : (((Finset.range (N₁ + 1)).filter Nat.Prime).card : ℝ) ≤
          (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) := by
        exact_mod_cast hpi_mono
      linarith
    have h2 : ((a + 1 : ℕ) : ℝ) < (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) * δ :=
      (div_lt_iff₀ hδ).mp h1
    have hcard' : δ * (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) ≤
        (((Finset.range (N + 1)).filter (fun n => n ∈ P)).card : ℝ) := by
      simpa using hcard
    linarith
  have hcard_gt : a + 1 < ((Finset.range (N + 1)).filter (fun n => n ∈ P)).card := by
    exact_mod_cast hlt
  have hnot_sub : ¬ ((Finset.range (N + 1)).filter (fun n => n ∈ P)) ⊆ Finset.range (a + 1) := by
    intro hsub
    have := Finset.card_le_card hsub
    simp at this
    omega
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨x, hxP, hxa⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hxP hxa
  exact ⟨x, hxP.2, by omega⟩

/-- Removing any finite set of bad primes preserves positive relative upper density in the primes. -/
theorem HasPositiveRelativePrimeDensity.sdiff_finite {P T : Set ℕ}
    (hP : HasPositiveRelativePrimeDensity P) (hT : T.Finite) :
    HasPositiveRelativePrimeDensity (P \ T) := by
  classical
  rcases hP with ⟨hPrime, δ, hδ, hDens⟩
  refine ⟨fun p hp => hPrime p hp.1, δ / 2, by linarith, ?_⟩
  intro N₀
  have hpi_unbdd : ∀ M : ℕ, ∃ N : ℕ, M < ((Finset.range (N + 1)).filter Nat.Prime).card := by
    intro M
    induction M with
    | zero =>
      refine ⟨2, ?_⟩
      exact Finset.card_pos.mpr ⟨2, by simp [Nat.prime_two]⟩
    | succ m ih =>
      rcases ih with ⟨N, hN⟩
      obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (N + 1)
      refine ⟨p, ?_⟩
      have hsub : (Finset.range (N + 1)).filter Nat.Prime ⊂ (Finset.range (p + 1)).filter Nat.Prime := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, by simp [hp_prime], by simp; omega⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
          exact ⟨by omega, hx.2⟩
      exact lt_of_le_of_lt hN (Finset.card_lt_card hsub)
  let tFin : Finset ℕ := hT.toFinset
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * (tFin.card : ℝ)) / δ)
  obtain ⟨N₁, hN₁⟩ := hpi_unbdd M
  obtain ⟨N, hNge, hcard⟩ := hDens (max N₀ N₁)
  refine ⟨N, le_trans (le_max_left _ _) hNge, ?_⟩
  have hN₁le : N₁ ≤ N := le_trans (le_max_right _ _) hNge
  have hpi_mono : ((Finset.range (N₁ + 1)).filter Nat.Prime).card ≤
      ((Finset.range (N + 1)).filter Nat.Prime).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  have hsub_union : (Finset.range (N + 1)).filter (fun n => n ∈ P) ⊆
      ((Finset.range (N + 1)).filter (fun n => n ∈ P \ T)) ∪ tFin := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Set.mem_sdiff] at hx ⊢
    by_cases hxT : x ∈ T
    · right; exact hT.mem_toFinset.mpr hxT
    · left; exact ⟨hx.1, hx.2, hxT⟩
  have hcard_le : ((Finset.range (N + 1)).filter (fun n => n ∈ P)).card ≤
      ((Finset.range (N + 1)).filter (fun n => n ∈ P \ T)).card + tFin.card :=
    le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le _ _)
  have hcard_le' : (((Finset.range (N + 1)).filter (fun n => n ∈ P)).card : ℝ) ≤
      (((Finset.range (N + 1)).filter (fun n => n ∈ P \ T)).card : ℝ) + (tFin.card : ℝ) := by
    exact_mod_cast hcard_le
  have ht_le : (tFin.card : ℝ) ≤ (δ / 2) * (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) := by
    have hM' : (M : ℝ) < (((Finset.range (N₁ + 1)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast hN₁
    have hmono' : (((Finset.range (N₁ + 1)).filter Nat.Prime).card : ℝ) ≤
        (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast hpi_mono
    have hlt : (2 * (tFin.card : ℝ)) / δ < (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) := by
      linarith
    have hmul : 2 * (tFin.card : ℝ) < (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) * δ :=
      (div_lt_iff₀ hδ).mp hlt
    linarith
  have hcard' : δ * (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) ≤
      (((Finset.range (N + 1)).filter (fun n => n ∈ P)).card : ℝ) := by
    simpa using hcard
  simpa using (show (δ / 2) * (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) ≤
      (((Finset.range (N + 1)).filter (fun n => n ∈ P \ T)).card : ℝ) by linarith)

/-- Evaluate a finite integer multivariate polynomial encoded as a list of `(coeff, exponents)`
terms at an assignment `x : ℕ → K`. -/
def EvalIntPoly {K : Type} [Field K] (p : List (ℤ × List ℕ)) (x : ℕ → K) : K :=
  (p.map fun (c, exps) =>
    (c : K) * (exps.zipIdx.map fun (e, i) => (x i) ^ e).prod).sum

/-- The decision problem for Hilbert's tenth problem over `K`:
whether a given multivariate polynomial with integer coefficients has a zero over `K`. -/
def HasFieldSolution (K : TotallyRealField) (p : List (ℤ × List ℕ)) : Prop :=
  ∃ x : ℕ → K.carrier, EvalIntPoly p x = 0

/-- An abstract CM elliptic curve `E_B : y(y + B) = x^3` over `F = K(√s, ζ_3)` with
`R = ℤ[ζ_3]`-action, marked split prime `p_*`, and Frobenius detecting-prime predicate. -/
structure MarkedCarrier (K : TotallyRealField) where
  F : Type
  [fieldF : Field F]
  [algKF : Algebra K.carrier F]
  B : F
  B_ne_zero : B ≠ 0
  pStar : ℕ
  pStar_prime : Nat.Prime pStar
  /-- Abstract `R = ℤ[ζ_3]`-rank of `E_B(F)`. -/
  rRank : ℕ
  /-- Size of torsion subgroup `E_B(F)_tors`. -/
  torsOrder : ℕ
  /-- Valuation mark `(1, 0, ..., 0)` above `p_*`. -/
  hasSinglePlaceMark : Prop
  /-- Detecting-prime property from §3: `p` splits completely in the Hilbert/ray base
  and simultaneously detects all conjugate cubic twists `τ(σ(B)/B)`. -/
  isDetectingPrime : ℕ → Prop
  /-- Canonical height `ĥ` on `E_B(F)` indexed by `R ≅ ℤ × ℤ`. -/
  canHeight : ℤ × ℤ → ℝ
  canHeight_nonneg : ∀ r, 0 ≤ canHeight r
  canHeight_quad : ∃ c > 0, ∀ a b : ℤ, canHeight (a, b) = c * ((a : ℝ)^2 - (a : ℝ)*(b : ℝ) + (b : ℝ)^2)

attribute [instance] MarkedCarrier.fieldF MarkedCarrier.algKF

/-- Certification that a `MarkedCarrier K` represents a genuine totally complex quartic
extension `F = K(√s, ζ_3)` with nontrivial `K`-involution `σ`, a genuine single-place
valuation mark `(1, 0, …, 0)` on `B` above `p_*` (`p_* ≡ 1 mod 24`), and a genuine
Frobenius detecting-prime predicate. -/
structure GenuineMarkedCarrier (K : TotallyRealField) (E : MarkedCarrier K) : Prop where
  isNumberFieldF : NumberField E.F
  degF_over_K : Module.finrank K.carrier E.F = 4
  totallyComplexF : ∀ v : NumberField.InfinitePlace E.F, ¬ v.IsReal
  pStar_mod_24 : E.pStar % 24 = 1
  /-- Nontrivial `K`-algebra involution `σ : F ≃_K F` (`σ(√s) = -√s`). -/
  involution :
    ∃ σ : E.F ≃ₐ[K.carrier] E.F,
      σ ≠ AlgEquiv.refl ∧ (∀ x : E.F, σ (σ x) = x)
  /-- Genuine `(1, 0, …, 0)` valuation mark on `B` at the finite places of `𝒪_F` above `p_*`. -/
  singlePlaceMark_actual :
    letI := isNumberFieldF
    ∃ a : HeightOneSpectrum (NumberField.RingOfIntegers E.F),
      ((E.pStar : ℤ) : NumberField.RingOfIntegers E.F) ∈ a.asIdeal ∧
      a.valuation E.F E.B = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) ∧
      ∀ a' : HeightOneSpectrum (NumberField.RingOfIntegers E.F),
        ((E.pStar : ℤ) : NumberField.RingOfIntegers E.F) ∈ a'.asIdeal →
        a' ≠ a →
        a'.valuation E.F E.B = 1

/-- Abstract 3-isogeny Selmer data over `F = K(√s, ζ_3)` (Schaefer–Fisher + CFT). -/
structure SelmerData (K : TotallyRealField) where
  dimPhi : ℕ
  dimPhiHat : ℕ
  localSelfAnnihilating : Prop
  rayClassTrivial : Prop

/-- Pulled-back height tube data over a totally real field `K` (Jaswal v2 Thms 1.6 and 10.2,
combined with the pullback `z = 1 + Q / ξ` and degree-8 contact polynomial `G(X)` of §4.3). -/
structure HeightTube (K : TotallyRealField) where
  /-- Exceptional finite places `S ⊇ Σ` excluded from the odd-contact product `M(ξ)`. -/
  badPlaces : Finset K.Place
  /-- Rational pullback scale `Q > 0` for `z = 1 + Q / ξ` (§4). -/
  pullbackQ : ℕ
  pullbackQ_pos : 0 < pullbackQ
  /-- Selected finite places where `1 / ξ` must be integral for rational completeness (§4). -/
  integralityPlaces : Finset K.Place
  /-- Monic degree-8 contact pullback polynomial `G(X) = ∏_{θ ∈ Θ} (X - θ) ∈ ℚ[X]` (§4.3). -/
  contactPoly : Polynomial ℚ
  contactPoly_monic : contactPoly.Monic
  contactPoly_deg : contactPoly.natDegree = 8
  /-- Existential tube membership `ξ ∈ Tube(K)`. -/
  inTube : K.carrier → Prop
  inTube_dioph : IsDiophantine inTube
  /-- Polynomial odd-contact height bound exponent `κ > 0` and constant `C_H > 0`. -/
  kappa : ℝ
  kappa_pos : 0 < kappa
  C_H : ℝ
  C_H_pos : 0 < C_H
  /-- Pulled-back odd-contact height inequality `h(ξ) ≤ C_H · M(ξ)^κ` where
  `M(ξ) = oddContactNorm badPlaces (G(ξ))`. -/
  height_bound : ∀ ξ : K.carrier, inTube ξ →
    K.height ξ ≤ C_H * (K.oddContactNorm badPlaces (Polynomial.aeval ξ contactPoly)) ^ kappa
  /-- Guarded rational completeness (§4): every rational `ξ > M ≥ 2Q` whose reciprocal `1 / ξ`
  is integral at the selected finite places `integralityPlaces` lies in `inTube`. -/
  contains_large_rat :
    ∃ M : ℕ, 2 * pullbackQ ≤ M ∧
      ∀ q : ℚ, (M : ℚ) < q →
        (∀ w ∈ integralityPlaces, 0 ≤ K.val w (algebraMap ℚ K.carrier q⁻¹)) →
        inTube (algebraMap ℚ K.carrier q)

/-- The pulled-back odd-contact norm `M(ξ) = ∏_{w ∉ badPlaces, v_w(G(ξ)) > 0 odd} N(w)`
associated to a height tube `H`. -/
noncomputable def HeightTube.contactNorm {K : TotallyRealField} (H : HeightTube K)
    (ξ : K.carrier) : ℝ :=
  K.oddContactNorm H.badPlaces (Polynomial.aeval ξ H.contactPoly)

lemma HeightTube.contactNorm_ge_one {K : TotallyRealField} (H : HeightTube K)
    (ξ : K.carrier) : 1 ≤ H.contactNorm ξ :=
  K.oddContactNorm_ge_one H.badPlaces (Polynomial.aeval ξ H.contactPoly)

/-- Étale-algebra tensor lift `𝒜 = K ⊗_ℚ F` and gated determinant norm `u = N_{𝒜/K}(1 - Z)`. -/
structure EtaleLiftSetup (K : TotallyRealField) (E : MarkedCarrier K) where
  A : Type
  [commRingA : CommRing A]
  [algKA : Algebra K.carrier A]
  [algFA : Algebra E.F A]
  pi : A →+* E.F
  detNorm : A → K.carrier
  /-- Characteristic polynomial Mahler-measure height bound exponent. -/
  liftConst : ℝ
  liftConst_nonneg : 0 ≤ liftConst

attribute [instance] EtaleLiftSetup.commRingA EtaleLiftSetup.algKA EtaleLiftSetup.algFA

/-- External Cited Input 1: Bhargava–Burungale v2 (`arXiv:2611.16130v2`), Lemma 2.2
(rational sufficiency for `(1 - c)(s^4 - c^2)(t^4 - c^2) = z^2`). -/
axiom bb_v2_lemma_2_2 :
  ∀ c : ℚ, 0 < c → c < 1 →
    (∃ d : ℕ, c.den = d ^ 2) →
    (∃ k : ℕ, 3 ≤ k ∧ (2 ^ k : ℤ) ∣ c.num) →
    (∃ m : ℕ, m % 8 = 7 ∧ ∃ r : ℚ, r ≠ 0 ∧ c = (m : ℚ) * r ^ 2) →
    ∃ s t z : ℚ, (1 - c) * (s ^ 4 - c ^ 2) * (t ^ 4 - c ^ 2) = z ^ 2

/-- External Cited Input 2a: Jaswal v2 (`Hexagon 2611.01058v2`), Theorem 1.6 (`√3 ∉ K`),
combined with the pullback `z = 1 + Q/ξ` of §4.3. Gated on `GenuineTotallyReal K`. -/
axiom jaswal_v2_thm_1_6 (K : TotallyRealField) (hGen : GenuineTotallyReal K)
    (h : K.hasSqrtThree = false) :
  Nonempty (HeightTube K)

/-- External Cited Input 2b: Jaswal v2 (`Hexagon 2611.01058v2`), Theorem 10.2 (`√3 ∈ K`),
combined with the two-prime pullback `z = 1 + Q/ξ` of §4.3. Gated on `GenuineTotallyReal K`. -/
axiom jaswal_v2_thm_10_2 (K : TotallyRealField) (hGen : GenuineTotallyReal K)
    (h : K.hasSqrtThree = true) :
  Nonempty (HeightTube K)

/-- External Cited Input 3 (§§2–3 combined): Alpöge–Bhargava–Ho–Shnidman (Prop. 3.1) +
Schaefer–Fisher 3-isogeny Kummer descent + CFT/Chebotarev density theorem over a genuine
totally real number field `K`. Produces a genuine totally complex quartic marked carrier `E`
(`GenuineMarkedCarrier K E`, `R`-rank 1, exact 3-torsion, `(1, 0, …, 0)` valuation mark above
`p_* ≡ 1 mod 24`) together with a prime set `𝒫` of genuine positive relative upper density
consisting of detecting primes for all conjugate cubic twists of `E`.

Bundling the existential carrier and its Chebotarev detecting-prime set eliminates any
universal quantification over unconstrained carrier predicates. -/
axiom abhs_cft_chebotarev_marked_carrier (K : TotallyRealField) (hGen : GenuineTotallyReal K) :
  ∃ (E : MarkedCarrier K) (P : Set ℕ),
    GenuineMarkedCarrier K E ∧
    E.rRank = 1 ∧ E.torsOrder = 3 ∧ E.hasSinglePlaceMark ∧
    HasPositiveRelativePrimeDensity P ∧ ∀ p ∈ P, E.isDetectingPrime p

/-- External Cited Input 4: Green–Tao (2008), Theorem 1.2 — arbitrarily long
arithmetic progressions inside any subset of the primes of positive relative upper density. -/
axiom green_tao_ap (P : Set ℕ) (hDens : HasPositiveRelativePrimeDensity P) (L : ℕ) :
  ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin L, a + j.val * d ∈ P

/-- External Cited Input 5: Daans (2021), Theorem 5.1 & Lemma 5.2 — existential
definability of semilocal valuation rings `𝒪_{K, S}` for any finite set `S` of finite places
of a genuine totally real number field `K`. -/
axiom daans_semilocal_ring (K : TotallyRealField) (hGen : GenuineTotallyReal K)
    (S : Finset K.Place) :
  IsDiophantine (fun x : K.carrier => ∀ w ∈ S, 0 ≤ K.val w x)

/-- External Cited Input 6: Denef (1975) & Denef–Lipshitz (1978) — ring-native
positive-existential definability of `ℤ` inside the Eisenstein ring `R = ℤ[ω]`. -/
axiom denef_lipshitz_Z_in_Eisenstein :
  IsRingDiophantine (fun x : EisensteinInt => ∃ n : ℤ, x = (n : EisensteinInt))

/-- External Cited Input 7: DPRM (Davis–Putnam–Robinson–Matiyasevich) — if `ℤ` is
Diophantine over a genuine totally real number field `K`, then Hilbert's tenth problem over `K`
is algorithmically undecidable (`¬ ComputablePred (HasFieldSolution K)`). -/
axiom dprm_undecidability (K : TotallyRealField) (hGen : GenuineTotallyReal K)
    (hNatZ : IsDiophantine (fun x : K.carrier => ∃ n : ℤ, x = algebraMap ℤ K.carrier n)) :
  ¬ ComputablePred (HasFieldSolution K)

/-- Lagrange's four-square theorem over `ℕ` (proved directly from Mathlib's `Nat.sum_four_squares`,
NOT an axiom). -/
theorem lagrange_four_squares (n : ℕ) :
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  exact ⟨a, b, c, d, h.symm⟩

end Stone1
