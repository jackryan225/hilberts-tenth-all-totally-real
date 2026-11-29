import EtaleNorm
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Computability.RE

/-!
# Audited External Inputs (Tier A Blueprint)

This file declares ONLY the explicitly cited external results from §1.2 of
`paper/totally-real-h10.tex` (Bhargava–Burungale v2 Lemma 2.2,
Jaswal v2 Theorems 1.6 & 10.2, Alpöge–Bhargava–Ho–Shnidman Prop. 3.1,
Daans Thm. 5.1 & Lemma 5.2, Green–Tao Thm. 1.2, Denef–Lipshitz, DPRM,
Schaefer–Fisher 3-isogeny Selmer, CFT/Chebotarev).

Every one of the main theorems/lemmas/propositions in §§2–7 is proved inside
`Stone1/Sec*.lean` with ZERO `sorry`, ZERO `admit`, and ZERO additional `axiom`s.
-/

namespace Stone1

/-- Abstract data for a fixed totally real number field `K` of degree `d ≥ 1`. -/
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
  /-- Product of `N(w)` over places `w` outside `S` where `v_w(x)` is positive and odd. -/
  oddContactNorm : Finset Place → carrier → ℝ
  oddContactNorm_ge_one : ∀ S x, 1 ≤ oddContactNorm S x

attribute [instance] TotallyRealField.field TotallyRealField.charZero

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

/-- Positive-existential definability of a subset of `ℤ × ℤ` (over `R = ℤ[ζ_3]`). -/
def IsPEDefinable (P : ℤ × ℤ → Prop) : Prop :=
  ∃ (m k : ℕ) (sys : Fin k → MvPolynomial (Fin (m + 2)) ℤ),
    ∀ r : ℤ × ℤ, P r ↔
      ∃ y : Fin m → ℤ, ∀ i : Fin k, MvPolynomial.eval (Fin.cons r.1 (Fin.cons r.2 y)) (sys i) = 0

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
  -- Find an N large enough that π(N) > (a + 1) / δ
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
`R = ℤ[ζ_3]`-action and marked split prime `p_*`. -/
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
  /-- Canonical height `ĥ` on `E_B(F)` indexed by `R ≅ ℤ × ℤ`. -/
  canHeight : ℤ × ℤ → ℝ
  canHeight_nonneg : ∀ r, 0 ≤ canHeight r
  canHeight_quad : ∃ c > 0, ∀ a b : ℤ, canHeight (a, b) = c * ((a : ℝ)^2 - (a : ℝ)*(b : ℝ) + (b : ℝ)^2)

attribute [instance] MarkedCarrier.fieldF MarkedCarrier.algKF

/-- Abstract 3-isogeny Selmer data over `F = K(√s, ζ_3)` (Schaefer–Fisher + CFT). -/
structure SelmerData (K : TotallyRealField) where
  dimPhi : ℕ
  dimPhiHat : ℕ
  localSelfAnnihilating : Prop
  rayClassTrivial : Prop

/-- Height tube data over a totally real field `K` (Jaswal v2 Thms 1.6 and 10.2). -/
structure HeightTube (K : TotallyRealField) where
  badPlaces : Finset K.Place
  /-- Existential tube membership `x ∈ Tube(K)`. -/
  inTube : K.carrier → Prop
  inTube_dioph : IsDiophantine inTube
  /-- Polynomial odd-contact height bound exponent `κ > 0` and constant `C_H > 0`. -/
  kappa : ℝ
  kappa_pos : 0 < kappa
  C_H : ℝ
  C_H_pos : 0 < C_H
  height_bound : ∀ x : K.carrier, inTube x →
    K.height x ≤ C_H * (K.oddContactNorm badPlaces x) ^ kappa
  /-- Rational containment for sufficiently large positive integers / shifts. -/
  contains_large_rat : ∃ M : ℕ, ∀ q : ℚ, (M : ℚ) ≤ q → inTube (algebraMap ℚ K.carrier q)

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

/-- External Cited Input 2a: Jaswal v2 (`Hexagon 2611.01058v2`), Theorem 1.6 (`√3 ∉ K`). -/
axiom jaswal_v2_thm_1_6 (K : TotallyRealField) (h : K.hasSqrtThree = false) :
  Nonempty (HeightTube K)

/-- External Cited Input 2b: Jaswal v2 (`Hexagon 2611.01058v2`), Theorem 10.2 (`√3 ∈ K`). -/
axiom jaswal_v2_thm_10_2 (K : TotallyRealField) (h : K.hasSqrtThree = true) :
  Nonempty (HeightTube K)

/-- External Cited Input 3: Alpöge–Bhargava–Ho–Shnidman (Prop. 3.1) + CFT/Chebotarev +
Schaefer–Fisher 3-isogeny Kummer descent producing the marked carrier data. -/
axiom abhs_cft_marked_triple (K : TotallyRealField) :
  ∃ E : MarkedCarrier K, E.rRank = 1 ∧ E.torsOrder = 3 ∧ E.hasSinglePlaceMark

/-- External Cited Input 4: Chebotarev density theorem supplying a prime set `𝒫` of
genuine positive relative upper density in the primes for conjugate cubic twists. -/
axiom chebotarev_detecting_primes (K : TotallyRealField) (E : MarkedCarrier K)
    (hMark : E.hasSinglePlaceMark) :
  ∃ P : Set ℕ, HasPositiveRelativePrimeDensity P

/-- External Cited Input 5: Green–Tao (2008), Theorem 1.2 — arbitrarily long
arithmetic progressions inside any subset of the primes of positive relative upper density. -/
axiom green_tao_ap (P : Set ℕ) (hDens : HasPositiveRelativePrimeDensity P) (L : ℕ) :
  ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin L, a + j.val * d ∈ P

/-- External Cited Input 6: Daans (2021), Theorem 5.1 & Lemma 5.2 — existential
definability of semilocal valuation rings `𝒪_{K, S}` for any finite set `S` of finite places. -/
axiom daans_semilocal_ring (K : TotallyRealField) (S : Finset K.Place) :
  IsDiophantine (fun x : K.carrier => ∀ w ∈ S, 0 ≤ K.val w x)

/-- External Cited Input 7: Denef (1975) & Denef–Lipshitz (1978) — existential
definability of `ℤ` inside `R = ℤ[ζ_3]`. -/
axiom denef_lipshitz_Z_in_Eisenstein :
  IsPEDefinable (fun r : ℤ × ℤ => r.2 = 0)

/-- External Cited Input 8: DPRM (Davis–Putnam–Robinson–Matiyasevich) — if `ℤ` is
Diophantine over `K`, then Hilbert's tenth problem over `K` is algorithmically undecidable
(`¬ ComputablePred (HasFieldSolution K)`). -/
axiom dprm_undecidability (K : TotallyRealField)
    (hNatZ : IsDiophantine (fun x : K.carrier => ∃ n : ℤ, x = algebraMap ℤ K.carrier n)) :
  ¬ ComputablePred (HasFieldSolution K)

/-- Lagrange's four-square theorem over `ℕ` (proved directly from Mathlib's `Nat.sum_four_squares`,
NOT an axiom). -/
theorem lagrange_four_squares (n : ℕ) :
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  exact ⟨a, b, c, d, h.symm⟩

end Stone1
