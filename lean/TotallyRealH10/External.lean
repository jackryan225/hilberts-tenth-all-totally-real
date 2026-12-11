import TotallyRealH10.ExternalInputs
import TotallyRealH10.Sec7_NativePolynomial
import Mathlib

set_option autoImplicit false

/-!
# Frozen external interface for Theorem 1.1 (lane L0)

This module states, as closed `Prop`s over genuine Mathlib objects, every theorem that the
manuscript `paper/totally-real-h10.tex` imports and that is not available in Mathlib. Nothing
here is an `axiom` and nothing is proved by `sorry`: each imported theorem is a
`def … : Prop`, and the bundle `ExternalInputs : Prop` is meant to be the single hypothesis of
the final theorem

`theorem theorem_1_1 (X : External.ExternalInputs) (K) … : External.Theorem1_1_Statement K`.

## Design rules

* Every statement quantifies over `(K : Type) [Field K] [NumberField K]` and Mathlib's
  `HeightOneSpectrum (𝓞 K)`, `K →+* ℝ`, `v.adicCompletion K`, `WeierstrassCurve`,
  `genuineWeilHeight`. None mentions the records `TotallyRealField`, `HeightTube`,
  `MarkedCarrier`, `SelmerData` or `EtaleLiftSetup` of `ExternalInputs.lean`.
* Each docstring names the source statement and where it was read. "Verified" means the
  encoding was compared with the local copy under `orchestrator-hub/papers/`. Sources that are
  not on disk are flagged "source not on disk"; those statements follow the manuscript's use.
* `PublishedExternalInputs` holds the six cited papers (DPRM, Green–Tao, Bhargava–Burungale,
  Daans, Alpöge–Bhargava–Ho–Shnidman, Jaswal). `ClassicalMathlibGaps` holds the textbook
  theorems that Mathlib lacks (Chebotarev, primes in ray classes, Mordell–Weil, Néron–Tate,
  3-isogeny descent and local duality, cubic Hilbert reciprocity, formal groups).

## Valuation conventions

Mathlib's `w.valuation K x : ℤᵐ⁰` is multiplicative, so for the additive valuation `v_w`:
`v_w(x) ≥ 0 ↔ w.valuation K x ≤ 1`, `v_w(x) ≥ 1 ↔ w.valuation K x < 1` (true for `x = 0`),
`v_w(x) < 0 ↔ 1 < w.valuation K x`, and `v_w(x) = n ↔ w.valuation K x = ofAdd (-n)`.
-/

namespace TotallyRealH10.External

open NumberField IsDedekindDomain
open scoped NumberField

/-! ## 0. Places and valuations -/

/-- The finite places of a number field: the maximal ideals of its ring of integers. -/
abbrev Place (K : Type) [Field K] [NumberField K] : Type := HeightOneSpectrum (𝓞 K)

section Places

variable {K : Type} [Field K] [NumberField K]

/-- `v_w(x) = n` for the normalized additive valuation at `w` (this forces `x ≠ 0`). -/
def ValEqAt (w : Place K) (x : K) (n : ℤ) : Prop :=
  w.valuation K x = WithZero.coe (Multiplicative.ofAdd (-n))

/-- `v_w(x)` is positive and odd. False for `x = 0`. -/
def HasPositiveOddValuation (w : Place K) (x : K) : Prop :=
  ∃ n : ℤ, 0 < n ∧ Odd n ∧ ValEqAt w x n

/-- The place `w` lies above the rational prime `p`. -/
def LiesAbove (w : Place K) (p : ℕ) : Prop :=
  ((p : ℤ) : 𝓞 K) ∈ w.asIdeal

/-- `w` lies above `p` and is unramified over `p`: `v_w(p) = 1`. -/
def UnramifiedAbove (w : Place K) (p : ℕ) : Prop :=
  LiesAbove w p ∧ ValEqAt w (p : K) 1

/-- `x` is totally positive: positive under every real embedding. -/
def TotallyPositive (x : K) : Prop :=
  ∀ φ : K →+* ℝ, 0 < φ x

end Places

/-! ## 1. DPRM -/

/-- **Davis–Putnam–Robinson (1961) and Matiyasevich (1970).** Every recursively enumerable
set of tuples of natural numbers is Diophantine, in the sense of Mathlib's `Dioph`.

Used in §7.2, item (1) of the definition of `Nat_K` (manuscript lines 1794–1810), where a
decidable relation on `ℤ^6` is replaced by a Diophantine equation. Mathlib proves only that
Pell solutions and exponentiation are Diophantine (`Mathlib/NumberTheory/Dioph.lean`).
Source not on disk; this is the standard statement. -/
def DPRM_REDiophantine : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℕ)), REPred (fun v : Fin n → ℕ => v ∈ S) → Dioph S

/-- **Negative solution of Hilbert's tenth problem over `ℤ`** (corollary of DPRM): no
algorithm decides whether a polynomial with integer coefficients, given by its list of
`(coefficient, exponents)` terms, has a zero in the integers.

This is the premise `hDPRM` of `MainTheorem.hilbert_tenth_undecidable_of_diophantine_Z`. -/
def DPRM_H10Z : Prop :=
  ¬ ComputablePred Sec7_IntegerReduction.HasIntegerSolution

/-! ## 2. Green–Tao -/

/-- **Green–Tao, Theorem 1.2** ("Szemerédi's theorem in the primes"), Ann. of Math. 167
(2008); verified against `green-tao-0404188.pdf`, p. 2:

"Let `A` be any subset of the prime numbers of positive relative upper density, thus
`limsup_{N→∞} π(N)⁻¹ |A ∩ [1, N]| > 0`. Then `A` contains infinitely many arithmetic
progressions of length `k` for all `k`."

`HasPositiveRelativePrimeDensity A` says `A ⊆ primes` and `|A ∩ [0, N]| ≥ δ π(N)` for some
`δ > 0` and arbitrarily large `N`, which is the `limsup` condition. A progression is a pair
`(a, d)` with `d > 0`. Used in the proof of Proposition 5.4 (manuscript line 1179). -/
def GreenTao_1_2 : Prop :=
  ∀ A : Set ℕ, HasPositiveRelativePrimeDensity A → ∀ k : ℕ,
    {ad : ℕ × ℕ | 0 < ad.2 ∧ ∀ j : ℕ, j < k → ad.1 + j * ad.2 ∈ A}.Infinite

/-! ## 3. Bhargava–Burungale, Lemma 2.2 -/

/-- Equation (2.1) of Bhargava–Burungale: `(1 - c)(s⁴ - c²)(t⁴ - c²) = z²`. -/
def BBEquation (c s t z : ℚ) : Prop :=
  (1 - c) * (s ^ 4 - c ^ 2) * (t ^ 4 - c ^ 2) = z ^ 2

/-- Bhargava–Burungale, Definition 2.1 (`H_10r.tex`, lines 160–162): "A rational number has a
square denominator if its positive denominator in lowest terms is a square." -/
def HasSquareDenominator (c : ℚ) : Prop :=
  IsSquare c.den

/-- `sqf(c) ≡ 7 (mod 8)` for `c > 0`. Here `sqf(c)` is "the signed squarefree integer in
`c ℚ^{×2}`" (`H_10r.tex`, line 147): the squarefree integer `j` with `c = j r²`. -/
def SqfCongSevenModEight (c : ℚ) : Prop :=
  ∃ j : ℕ, Squarefree j ∧ j % 8 = 7 ∧ ∃ r : ℚ, r ≠ 0 ∧ c = (j : ℚ) * r ^ 2

/-- **Bhargava–Burungale, arXiv:2611.16130, Lemma 2.2, converse direction**; verified
against `bb-2611.16130/H_10r.tex`, lines 166–175:

"Conversely, a solution exists if `c` has a square denominator and
`0 < c < 1`, `v₂(c) ≥ 3`, `sqf(c) ≡ 7 (mod 8)`."

Used in the proof of Proposition 5.4(3) (manuscript lines 1241–1268). The other direction of
the lemma is elementary and is proved below as `BB_Lemma_2_2_necessity`. -/
def BB_Lemma_2_2_converse : Prop :=
  ∀ c : ℚ, HasSquareDenominator c → 0 < c → c < 1 → 3 ≤ padicValRat 2 c →
    SqfCongSevenModEight c → ∃ s t z : ℚ, BBEquation c s t z

/-! ## 4. Daans, Theorem 5.1 and Lemma 5.2 -/

section Daans

/-- Daans, Proposition 3.1(1) (Documenta Math. 26, p. 1857): for `b(1 + 4a) ≠ 0` the
quaternion algebra `[a, b)_L` (generators `u² - u = a`, `v² = b`, `uv + vu = v`) is split
if and only if `b = x² + xy - ay²` for some `x, y ∈ L`. We use this as the definition of
"split", which avoids Brauer groups. -/
def DaansSplit {L : Type} [Field L] (a b : L) : Prop :=
  ∃ x y : L, b = x ^ 2 + x * y - a * y ^ 2

variable {K : Type} [Field K] [NumberField K]

/-- "A quaternion algebra `Q` over a global field is nonreal if and only if `Q` is split
over every embedding into `ℝ`" (Daans, p. 1859). -/
def DaansNonreal (a b : K) : Prop :=
  ∀ φ : K →+* ℝ, DaansSplit (φ a) (φ b)

/-- `w ∈ Δ([a, b)_K)`: the algebra does not split over the completion `K_w`
(Daans, p. 1859: `ΔQ = {v ∈ V_K | Q_{K_v} is not split}`). -/
def DaansRamified (a b : K) (w : Place K) : Prop :=
  ¬ DaansSplit (algebraMap K (w.adicCompletion K) a) (algebraMap K (w.adicCompletion K) b)

/-- `x ∈ T([a, b)_K, [a', b')_K) = ⋂ {O_v | v ∈ Δ(Q) ∩ Δ(Q')}` (Daans, p. 1860), with the
convention that the empty intersection is `K`. -/
def DaansT (a b a' b' x : K) : Prop :=
  ∀ w : Place K, DaansRamified a b w → DaansRamified a' b' w → w.valuation K x ≤ 1

/-- The reduced norm of `x₁ + x₂u + x₃v + x₄uv ∈ [a, b)_K` (Daans, p. 1856):
`Nrd(x) = x₁² + x₁x₂ - ax₂² - b(x₃² + x₃x₄ - ax₄²)`. The reduced trace is `2x₁ + x₂`. -/
def DaansNrd (a b x₁ x₂ x₃ x₄ : K) : K :=
  x₁ ^ 2 + x₁ * x₂ - a * x₂ ^ 2 - b * (x₃ ^ 2 + x₃ * x₄ - a * x₄ ^ 2)

/-- `t ∈ S(Q) = {Trd(x) | x ∈ Q ∖ K, Nrd(x) = 1}` for `Q = [a, b)_K` (Daans, p. 1860).
The element `x₁ + x₂u + x₃v + x₄uv` lies in `K` exactly when `x₂ = x₃ = x₄ = 0`. -/
def DaansS (a b t : K) : Prop :=
  ∃ x₁ x₂ x₃ x₄ : K, ¬ (x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0) ∧ DaansNrd a b x₁ x₂ x₃ x₄ = 1 ∧
    t = 2 * x₁ + x₂

/-- The `∃₃` formula displayed in the proof of Daans's Lemma 5.2 (p. 1860):
`∃ x₁ x₃ x₄, x₁² + x₁(t - 2x₁) - a(t - 2x₁)² - b(x₃² + x₃x₄ - ax₄²) = 1`.
It drops the condition `x ∉ K`, so it also holds for `t = ±2`. -/
def DaansSFormula (a b t : K) : Prop :=
  ∃ x₁ x₃ x₄ : K, DaansNrd a b x₁ (t - 2 * x₁) x₃ x₄ = 1

end Daans

/-- **Daans, Theorem 5.1** (Documenta Math. 26 (2021), 1851–1869; arXiv:1812.04372v5),
verified against `daans-1812.04372v5.pdf`, p. 1860:

"Let `Q, Q'` be nonreal quaternion algebras over a global field `K`. Then
`T(Q, Q') = S(Q) + S(Q')`."

Specialization: `K` is a number field. Every quaternion algebra over `K` has the form
`[a, b)_K` with `b(1 + 4a) ≠ 0` (Daans, p. 1856), so writing `Q = [a, b)_K` and
`Q' = [a', b')_K` loses nothing. The manuscript uses `(-1, b)_K ≅ [-1/2, b)_K`
(§4.3, lines 826–844, and §7.2, lines 1830–1844). -/
def Daans_Theorem_5_1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b a' b' : K),
    (1 + 4 * a) * b ≠ 0 → (1 + 4 * a') * b' ≠ 0 → DaansNonreal a b → DaansNonreal a' b' →
    ∀ x : K, DaansT a b a' b' x ↔ ∃ y : K, DaansS a b y ∧ DaansS a' b' (x - y)

/-- **Daans, Lemma 5.2, formula `φ₁`**, verified against `daans-1812.04372v5.pdf`, p. 1860:
there is an `∃₇` formula `φ₁(X, A, B, A', B')` that defines `T([a, b)_K, [a', b')_K)` in
every global field `K`, for all `a, b, a', b'` with `(1 + 4a)b(1 + 4a')b' ≠ 0` and both
algebras nonreal.

We record the formula that the proof constructs: `∃ y`, then the `∃₃` formula for
`S([a, b)_K)` at `y` and for `S([a', b')_K)` at `x - y`. The seven quantified variables are
`y, x₁, x₃, x₄, x₁', x₃', x₄'`. The lemma also gives formulas `φ₂`, `φ₃` for `T⁻¹` and `T^×`,
which the manuscript does not use.

The printed proof equates `S([a, b)_K)` with the `∃₃` formula, which also admits the scalars
`x = ±1` (traces `±2`). The manuscript notes (lines 833–836) that this does not change the
sum, because `±2` lies in every `O_v`. -/
def Daans_Lemma_5_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b a' b' : K),
    (1 + 4 * a) * b ≠ 0 → (1 + 4 * a') * b' ≠ 0 → DaansNonreal a b → DaansNonreal a' b' →
    ∀ x : K, DaansT a b a' b' x ↔ ∃ y : K, DaansSFormula a b y ∧ DaansSFormula a' b' (x - y)

/-! ## 5. Alpöge–Bhargava–Ho–Shnidman, Proposition 3.1 -/

/-- "`p ∈ I` with `Nm((p)) / Nm(I)` prime" (ABHS, Proposition 3.1, first bullet). -/
def IsIdealPrimeElement {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) (p : 𝓞 F) :
    Prop :=
  p ∈ I ∧ ∃ l : ℕ, l.Prime ∧ Ideal.absNorm (Ideal.span {p}) = l * Ideal.absNorm I

/-- **Alpöge–Bhargava–Ho–Shnidman, Proposition 3.1** (Invent. Math. 243 (2026);
arXiv:2501.18774), verified against `abhs-2501.18774/mainv2.tex`, lines 370–377:

"Let `F` be a totally complex number field. Let `I ⊆ O_F` be an ideal. Let `C ∈ ℤ⁺` be prime
to `I`. Let `β ∈ 2O_F` be nonzero. Let `u₁, u₂, u₃ ∈ (O_F/(C))^×` be such that
`u₁ + βu₂ ≡ u₃ (mod C)`. Then there exist infinitely many triples `(p₁, p₂, p₃) (mod O_F^×)`
such that: `pᵢ ∈ I` with `Nm((pᵢ))/Nm(I)` prime; `p₁ + βp₂ = p₃`; and `pᵢ ≡ uᵢ (mod C)`."

Encoding choices:
* `C` is a positive rational integer, and `C` prime to `I` means `(C) + I = O_F`.
* The residues `uᵢ` are given by representatives in `O_F` that are coprime to `C`.
* `I ≠ ⊥` is added: for `I = 0` the conclusion is false as written (`0/0` is not prime), so
  the source assumes it silently.
* "Infinitely many triples modulo `O_F^×`": no finite set `T` of triples contains a diagonal
  unit multiple of every solution. This is the weakest reading of the phrase.

The source has no hypothesis `C ∣ β`; that holds in the manuscript's application
(§2.4, lines 518–528, with `I = O_F` and `(p₁, p₂, p₃) = (-n₁, m₁, l₁)`). -/
def ABHS_Proposition_3_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (I : Ideal (𝓞 F)) (C : ℕ) (β u₁ u₂ u₃ : 𝓞 F),
    I ≠ ⊥ → 0 < C → Ideal.span {(C : 𝓞 F)} ⊔ I = ⊤ → β ≠ 0 → (2 : 𝓞 F) ∣ β →
    IsCoprime u₁ (C : 𝓞 F) → IsCoprime u₂ (C : 𝓞 F) → IsCoprime u₃ (C : 𝓞 F) →
    (C : 𝓞 F) ∣ u₁ + β * u₂ - u₃ →
    ∀ T : Finset (𝓞 F × 𝓞 F × 𝓞 F),
      ∃ p₁ p₂ p₃ : 𝓞 F,
        IsIdealPrimeElement I p₁ ∧ IsIdealPrimeElement I p₂ ∧ IsIdealPrimeElement I p₃ ∧
        p₁ + β * p₂ = p₃ ∧
        (C : 𝓞 F) ∣ p₁ - u₁ ∧ (C : 𝓞 F) ∣ p₂ - u₂ ∧ (C : 𝓞 F) ∣ p₃ - u₃ ∧
        ∀ t ∈ T, ∀ ε : (𝓞 F)ˣ,
          (p₁, p₂, p₃) ≠ ((ε : 𝓞 F) * t.1, (ε : 𝓞 F) * t.2.1, (ε : 𝓞 F) * t.2.2)

/-! ## 6. Jaswal, Theorems 1.6 and 10.2 -/

section JaswalData

/-- `D_q = q² + 3` (Jaswal, §3.1, p. 16). -/
def jaswalD (q : ℕ) : ℚ := (q : ℚ) ^ 2 + 3

/-- `a_q = (q - 3)(q + 1) / D_q` (Jaswal, §3.1, p. 16). -/
def jaswalA (q : ℕ) : ℚ := ((q : ℚ) - 3) * ((q : ℚ) + 1) / jaswalD q

/-- `b_q = (q - 1)(q + 3) / D_q²` (Jaswal, §3.1, p. 16). -/
def jaswalB (q : ℕ) : ℚ := ((q : ℚ) - 1) * ((q : ℚ) + 3) / jaswalD q ^ 2

/-- `g_q(z) = (a_q z + b_q - q z²)(a_q z + b_q - 4q z²) / (4q²)`, Jaswal's equation (3.1). -/
def jaswalG {L : Type} [Field L] (q : ℕ) (z : L) : L :=
  (((jaswalA q : ℚ) : L) * z + ((jaswalB q : ℚ) : L) - (q : L) * z ^ 2) *
    (((jaswalA q : ℚ) : L) * z + ((jaswalB q : ℚ) : L) - 4 * (q : L) * z ^ 2) /
      (4 * (q : L) ^ 2)

/-- The six finite contacts `γ₁, …, γ₆` of `C_q ⊂ ℙ¹(ℚ)` (Jaswal, §3.1, p. 16):
`γ₁ = 0`, `γ₂ = -(q-1)(q+3)/((q-3)(q+1)D_q)`, `γ₃ = (q-1)/D_q`, `γ₄ = -(q+3)/(qD_q)`,
`γ₅ = (q-1)(q+3)/(4qD_q)`, `γ₆ = -1/D_q`. The seventh point of `C_q` is `∞`. -/
def jaswalContacts (q : ℕ) : List ℚ :=
  [0,
   -(((q : ℚ) - 1) * ((q : ℚ) + 3)) / (((q : ℚ) - 3) * ((q : ℚ) + 1) * jaswalD q),
   ((q : ℚ) - 1) / jaswalD q,
   -((q : ℚ) + 3) / ((q : ℚ) * jaswalD q),
   ((q : ℚ) - 1) * ((q : ℚ) + 3) / (4 * (q : ℚ) * jaswalD q),
   -1 / jaswalD q]

variable {K : Type} [Field K] [NumberField K]

/-- "`z` has positive odd contact with `γᵢ` at `P` if `v_P(z - γᵢ)` is positive and odd, and
with `∞` if `v_P(1/z)` is positive and odd" (Jaswal, p. 5). This says that `z` has positive
odd contact with some point of `C_q` at `w`. -/
def JaswalOddContact (q : ℕ) (w : Place K) (z : K) : Prop :=
  (∃ γ ∈ jaswalContacts q, HasPositiveOddValuation w (z - ((γ : ℚ) : K))) ∨
    HasPositiveOddValuation w z⁻¹

/-- The condition on `Σ` stated before Jaswal's Theorem 1.6 (p. 5): "a finite set of primes
of `K` containing every prime above a rational prime `p ≤ 324`, every prime above `q`, and
every prime at which a nonzero finite contact, or the difference of two distinct finite
contacts, has nonzero valuation." -/
def JaswalAdmissible (q : ℕ) (S : Finset (Place K)) : Prop :=
  (∀ (w : Place K) (p : ℕ), p.Prime → p ≤ 324 → LiesAbove w p → w ∈ S) ∧
  (∀ w : Place K, LiesAbove w q → w ∈ S) ∧
  (∀ w : Place K, ∀ γ ∈ jaswalContacts q, γ ≠ 0 → w.valuation K ((γ : ℚ) : K) ≠ 1 → w ∈ S) ∧
  (∀ w : Place K, ∀ γ ∈ jaswalContacts q, ∀ γ' ∈ jaswalContacts q, γ ≠ γ' →
    w.valuation K (((γ - γ' : ℚ)) : K) ≠ 1 → w ∈ S)

open Classical in
/-- `N_Σ(z) = ∏ N P`, "the product over the primes `P ∉ Σ` at which `z` has positive odd
contact with a point of `C_q` (an empty product is 1)" (Jaswal, p. 5). Each prime is counted
once. For `z ∉ C_q` only finitely many primes qualify, so the `finprod` is the product. -/
noncomputable def jaswalOddContactNorm (q : ℕ) (S : Finset (Place K)) (z : K) : ℝ :=
  ∏ᶠ w : Place K, if w ∉ S ∧ JaswalOddContact q w z then (Ideal.absNorm w.asIdeal : ℝ) else 1

/-- The positive tube `D = {z ∈ K : v_q(z - 1) ≥ 1 and g_q(z) is totally positive}`
(Jaswal, p. 5). -/
def jaswalTube (q : ℕ) (qq : Place K) : Set K :=
  {z | qq.valuation K (z - 1) < 1 ∧ TotallyPositive (jaswalG q z)}

/-- The positive tube at two primes,
`D' = {z ∈ K : v_q(z - 1) ≥ 1, v_q'(z - 1) ≥ 1 and g_q(z) is totally positive}`
(Jaswal, Definition 10.1, p. 41). -/
def jaswalTubeTwo (q : ℕ) (qq qq' : Place K) : Set K :=
  {z | qq.valuation K (z - 1) < 1 ∧ qq'.valuation K (z - 1) < 1 ∧
    TotallyPositive (jaswalG q z)}

/-- `c` is a square modulo `w`, for `c` a unit at `w`: some `y ∈ K` has `v_w(y² - c) ≥ 1`.
Such a `y` is a unit at `w`, and its residue class is a square root of `c`. -/
def IsSquareMod (w : Place K) (c : K) : Prop :=
  ∃ y : K, w.valuation K (y ^ 2 - c) < 1

/-- **Jaswal, Definition 10.1** (p. 41), verified against `jaswal-2611.01058v2.pdf`:
"A tube datum at two primes for `K` is a quadruple `(q, q, q', q')` such that
(T1) `q ≥ 7` is a prime with `q ≡ 3 (mod 4)`, and `q` is a prime of `K` above `q`, unramified
over `q`, of residue degree one;
(T2) `q'` is a prime not dividing `6qD_q`, and `q'` is a prime of `K` above `q'`, unramified
over `q'`, of residue degree one, such that `g_q(1)` is a `q'`-adic unit and neither `-1` nor
`3g_q(1)` is a square modulo `q'`." -/
def JaswalTubeDatum (q : ℕ) (qq : Place K) (q' : ℕ) (qq' : Place K) : Prop :=
  (q.Prime ∧ 7 ≤ q ∧ q % 4 = 3 ∧ UnramifiedAbove qq q ∧ Ideal.absNorm qq.asIdeal = q) ∧
  (q'.Prime ∧ ¬ (q' ∣ 6 * q * (q ^ 2 + 3)) ∧ UnramifiedAbove qq' q' ∧
    Ideal.absNorm qq'.asIdeal = q' ∧
    padicValRat q' (jaswalG (L := ℚ) q 1) = 0 ∧
    ¬ IsSquareMod qq' (-1 : K) ∧
    ¬ IsSquareMod qq' (((3 * jaswalG (L := ℚ) q 1 : ℚ)) : K))

end JaswalData

/-- **Jaswal, arXiv:2611.01058v2 ("Hexagon"), Theorem 1.6**, verified against
`jaswal-2611.01058v2.pdf`, p. 5:

"Let `q ≡ 7 (mod 12)` be a prime, let `q` be a prime of `K` above `q` that is unramified over
`q` and has odd residue degree, and let `Σ`, `N_Σ` and `D` be as above. Then `D ∩ C_q = ∅`,
and there are constants `H > 0` and `κ > 0` such that `h(z) ≤ H N_Σ(z)^κ` for every `z ∈ D`."

`K` is "a totally real number field of degree `n_K`" and `h` is "the absolute logarithmic
Weil height", which is `genuineWeilHeight K`. The theorem does not assume `√3 ∉ K`; such
`q, q` exist exactly in that case (Jaswal, p. 5, and Lemma 3.1). Used in §4.1 (manuscript
lines 748–783). -/
def Jaswal_Theorem_1_6 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (q : ℕ) (qq : Place K) (S : Finset (Place K)),
    q.Prime → q % 12 = 7 → UnramifiedAbove qq q →
    (∃ f : ℕ, Odd f ∧ Ideal.absNorm qq.asIdeal = q ^ f) → JaswalAdmissible q S →
    (∀ z ∈ jaswalTube q qq, ∀ γ ∈ jaswalContacts q, z ≠ ((γ : ℚ) : K)) ∧
    ∃ H κ : ℝ, 0 < H ∧ 0 < κ ∧
      ∀ z ∈ jaswalTube q qq, genuineWeilHeight K z ≤ H * jaswalOddContactNorm q S z ^ κ

/-- **Jaswal, Theorem 10.2**, verified against `jaswal-2611.01058v2.pdf`, p. 41:

"Suppose that `√3 ∈ K`, let `(q, q, q', q')` be a tube datum at two primes for `K`, and let
`Σ` be a set as before Theorem 1.6 that also contains every prime above `q'`. Then
`D' ∩ C_q = ∅`, and there are constants `H > 0` and `κ > 0` such that `h(z) ≤ H N_Σ(z)^κ`
for every `z ∈ D'`."

Used in §4.2 (manuscript lines 785–822). -/
def Jaswal_Theorem_10_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (q : ℕ) (qq : Place K) (q' : ℕ) (qq' : Place K) (S : Finset (Place K)),
    (∃ r : K, r ^ 2 = 3) → JaswalTubeDatum q qq q' qq' → JaswalAdmissible q S →
    (∀ w : Place K, LiesAbove w q' → w ∈ S) →
    (∀ z ∈ jaswalTubeTwo q qq qq', ∀ γ ∈ jaswalContacts q, z ≠ ((γ : ℚ) : K)) ∧
    ∃ H κ : ℝ, 0 < H ∧ 0 < κ ∧
      ∀ z ∈ jaswalTubeTwo q qq qq',
        genuineWeilHeight K z ≤ H * jaswalOddContactNorm q S z ^ κ

/-- **Jaswal, Lemma 3.1**, verified against `jaswal-2611.01058v2.pdf`, p. 17:
"If `√3 ∉ K`, there are infinitely many primes `q ≡ 7 (mod 12)` for which some prime of `K`
above `q` is unramified over `q` and has residue degree one."

`K` is totally real (standing assumption of Jaswal's §3). Used in §4.1 to choose `q > 324`.
Jaswal proves it from Chebotarev's theorem. -/
def Jaswal_Lemma_3_1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K],
    (¬ ∃ r : K, r ^ 2 = 3) →
    {q : ℕ | q.Prime ∧ q % 12 = 7 ∧
      ∃ qq : Place K, UnramifiedAbove qq q ∧ Ideal.absNorm qq.asIdeal = q}.Infinite

/-- **Jaswal, Lemma 10.3**, verified against `jaswal-2611.01058v2.pdf`, p. 41:
"If `√3 ∈ K`, then `K` has a tube datum at two primes, with `q ≡ q' ≡ 11 (mod 12)`."

The manuscript applies it to the normal closure of `K` (§4.2, lines 787–799). -/
def Jaswal_Lemma_10_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K],
    (∃ r : K, r ^ 2 = 3) →
    ∃ (q : ℕ) (qq : Place K) (q' : ℕ) (qq' : Place K),
      JaswalTubeDatum q qq q' qq' ∧ q % 12 = 11 ∧ q' % 12 = 11

/-! ## 7. Classical theorems absent from Mathlib -/

section Chebotarev

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The prime `P` of `L` lies over the prime `p` of `K`. -/
def LiesOver (P : Place L) (p : Place K) : Prop :=
  P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = p.asIdeal

variable (L) in
/-- `p` is unramified in `L`: every prime `P` over `p` has `v_P(x) = 1` for some `x ∈ p`. -/
def UnramifiedIn (p : Place K) : Prop :=
  ∀ P : Place L, LiesOver P p → ∃ x : 𝓞 K, x ∈ p.asIdeal ∧ ValEqAt P (algebraMap (𝓞 K) L x) 1

/-- `σ` is a Frobenius element at `P` over `p`: `σ x ≡ x^{N p} (mod P)` for all `x ∈ O_L`. -/
def IsFrobeniusAt (σ : L ≃ₐ[K] L) (p : Place K) (P : Place L) : Prop :=
  ∀ x : 𝓞 L, P.valuation L (σ (x : L) - (x : L) ^ Ideal.absNorm p.asIdeal) < 1

variable (K) in
/-- The set `S` of primes of `K` has natural density `δ`:
`#{p ∈ S : N p ≤ x} / #{p : N p ≤ x} → δ` as `x → ∞`. -/
def HasNaturalPrimeDensity (S : Set (Place K)) (δ : ℝ) : Prop :=
  Filter.Tendsto
    (fun x : ℕ =>
      (Nat.card {p : Place K // p ∈ S ∧ Ideal.absNorm p.asIdeal ≤ x} : ℝ) /
        (Nat.card {p : Place K // Ideal.absNorm p.asIdeal ≤ x} : ℝ))
    Filter.atTop (nhds δ)

end Chebotarev

/-- **Chebotarev's density theorem**, natural-density form. For a finite Galois extension
`L/K` of number fields and a subset `C ⊆ Gal(L/K)` stable under conjugation, the primes `p`
of `K`, unramified in `L`, whose Frobenius class lies in `C` have natural density `|C|/|G|`.

The manuscript cites Milne, *Class Field Theory*, Ch. VIII §7, and uses the theorem for
`p_*` (§2.1), `p₀` (§4.3) and Proposition 3.1 (natural density `(2/3)^{m/2}/[T:ℚ]`).
Source not on disk. Textbooks often state Dirichlet density; the natural-density form is
also classical and is what Proposition 3.1 claims. -/
def Chebotarev : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (C : Set (L ≃ₐ[K] L)),
    (∀ σ τ : L ≃ₐ[K] L, σ ∈ C → τ * σ * τ⁻¹ ∈ C) →
    HasNaturalPrimeDensity K
      {p : Place K | UnramifiedIn L p ∧
        ∃ P : Place L, LiesOver P p ∧ ∃ σ ∈ C, IsFrobeniusAt σ p P}
      ((Nat.card C : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ))

/-- **Primes in ray classes** (Dirichlet–Hecke; equivalently Chebotarev for the ray class
field of modulus `m`). For nonzero ideals `m` and `a` with `a` prime to `m`, infinitely many
primes `q` satisfy `q · a = (Q)` with `Q ≡ 1 (mod m)`: the ray class of `a⁻¹` modulo `m`
contains infinitely many primes.

This is how "Chebotarev applied to `F(M)/F`" is used in Proposition 2.2 (manuscript lines
461–476, citing Milne, *Class Field Theory*, Ch. V §§3, 5). The modulus has no archimedean
part, which is all that a totally complex `F` needs. Source not on disk. -/
def PrimesInRayClasses : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m a : Ideal (𝓞 F)),
    m ≠ ⊥ → a ≠ ⊥ → a ⊔ m = ⊤ →
    {q : Place F | ∃ Q : 𝓞 F, Q - 1 ∈ m ∧ q.asIdeal * a = Ideal.span {Q}}.Infinite

/-- **Mordell–Weil theorem** (Silverman, *The Arithmetic of Elliptic Curves*, Ch. VIII):
the group of rational points of an elliptic curve over a number field is finitely generated.
Used in the proof of Theorem 2.3, Step 2 (manuscript line 583). Source not on disk. -/
def MordellWeil : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic], Module.Finite ℤ W.toAffine.Point

/-- **Néron–Tate canonical height** (Silverman, Ch. VIII §9). An elliptic curve over a number
field `F` carries a function `ĥ : E(F) → ℝ` that satisfies the parallelogram law, differs
from `½ h(x(P))` by a bounded amount, and vanishes exactly on torsion points. Here `h` is the
absolute logarithmic Weil height.

Used for `C_E`, `ĥ(P₀) > 0` and `ĥ([λ]P) = |λ|² ĥ(P)` (manuscript lines 1396–1403 and
1530–1544). The other standard properties (`ĥ ≥ 0`, `ĥ(nP) = n²ĥ(P)`, and the limit formula)
follow from these three. Source not on disk. -/
def NeronTate : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic],
    ∃ hhat : W.toAffine.Point → ℝ,
      (∀ P Q : W.toAffine.Point, hhat (P + Q) + hhat (P - Q) = 2 * hhat P + 2 * hhat Q) ∧
      (∀ P : W.toAffine.Point, hhat P = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0) ∧
      ∃ C : ℝ, ∀ (x y : F) (h : W.toAffine.Nonsingular x y),
        |hhat (.some x y h) - genuineWeilHeight F x / 2| ≤ C

section MarkedCurve

/-- The curve `E_A : y(y + A) = x³`, as the Weierstrass curve `y² + Ay = x³`. It agrees with
`MarkedCarrier.curve` and with `Sec2_MarkedCurvePoints.model`. -/
def markedCurve {L : Type} [Field L] (A : L) : WeierstrassCurve L := ⟨0, 0, A, 0, 0⟩

/-- A representative of the 3-isogeny Kummer class `δ_φ(P) ∈ L^×/L^{×3}` (§2.2, manuscript
lines 351–358): `δ(O) = 1`, `δ(0, 0) = [A]⁻¹`, and `δ(x, y) = [y]` for `y ≠ 0`. At `(0, -A)`
this gives `[-A] = [A]`. -/
def kummerRep {L : Type} [Field L] [DecidableEq L] (A : L) :
    (markedCurve A).toAffine.Point → L
  | .zero => 1
  | .some _ y _ => if y = 0 then A⁻¹ else y

/-- The graph of the complex multiplication `[ζ](x, y) = (ζx, y)` on `E_A`. -/
def CMGraph {L : Type} [Field L] (ζ A : L) :
    (markedCurve A).toAffine.Point → (markedCurve A).toAffine.Point → Prop
  | .zero, .zero => True
  | .some x y _, .some x' y' _ => x' = ζ * x ∧ y' = y
  | _, _ => False

/-- The set of elements of `L^×` whose cube class lies in `δ_φ(E_A(L))`, written with
equations only: the classes of `1`, of `A⁻¹`, and of `y` for points `(x, y)` with `y ≠ 0`.
For `L = F_v` this is the local Kummer image `W_v(A)` of §2.2. -/
def KummerImage {L : Type} [Field L] (A : L) : Set L :=
  {c | ∃ t : L, t ≠ 0 ∧
    (c = t ^ 3 ∨ c * A = t ^ 3 ∨ ∃ x y : L, y ≠ 0 ∧ y * (y + A) = x ^ 3 ∧ c = y * t ^ 3)}

end MarkedCurve

/-- **The 3-isogeny Kummer map of `y(y + A) = x³`** (explicit descent by `φ = 1 - [ζ]`). Over
a field `L` of characteristic zero that contains a primitive cube root of unity `ζ`, the map
`P ↦ kummerRep A P` is a homomorphism `E_A(L) → L^×/L^{×3}` whose kernel is `φ(E_A(L))`.

The manuscript states this in §2.2 (lines 351–375) and cites Schaefer, *Computing a Selmer
group of a Jacobian using functions on the curve*, Theorem 2.3, and Fisher, Lemma 1.1.
Sources not on disk; this is the statement as the manuscript uses it. It gives the injection
`E_A(F)/φE_A(F) ↪ S(A)` (line 427), over `F` and over every completion. -/
def ThreeIsogenyKummerMap : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (ζ A : L),
    ζ ^ 2 + ζ + 1 = 0 → A ≠ 0 →
    (∀ P Q : (markedCurve A).toAffine.Point,
      ∃ t : L, t ≠ 0 ∧ kummerRep A (P + Q) = kummerRep A P * kummerRep A Q * t ^ 3) ∧
    (∀ P : (markedCurve A).toAffine.Point,
      (∃ t : L, kummerRep A P = t ^ 3) ↔
        ∃ R R' : (markedCurve A).toAffine.Point, CMGraph ζ A R R' ∧ P = R - R')

section CubicSymbol

variable (F : Type) [Field F] [NumberField F]

/-- A family of local pairings `(·,·)_v : F_v^× × F_v^× → ℤ/3`, one for each finite place.
The value `k` stands for the cube root of unity `ζ^k`. -/
abbrev CubicSymbolFamily : Type :=
  ∀ v : Place F, (v.adicCompletion F)ˣ → (v.adicCompletion F)ˣ → ZMod 3

variable {F} in
/-- The image of a global unit in the completion at `v`. -/
noncomputable def toCompletionUnit (v : Place F) (a : Fˣ) : (v.adicCompletion F)ˣ :=
  Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a

/-- The properties of the cubic Hilbert symbols of a number field `F ∋ ζ = ζ₃` that §2 uses.

* `bilinear_left`, `bilinear_right`: bimultiplicativity.
* `norm_criterion`: `(a, b)_v = 1` if and only if `b` is a norm from `F_v(∛a)`, that is,
  `b = x³ + ay³ + a²z³ - 3axyz` for some `x, y, z ∈ F_v`.
* `nondegenerate`: the left kernel consists of the cubes.
* `tame`: at `v ∤ 3`, for a unit `a` with `a^{(Nv-1)/3} ≡ ζ^k (mod v)` and `v(b) = n`,
  `(a, b)_v = ζ^{εkn}`, with one sign `ε = ±1` for all `v` (the sign depends on the
  convention; compare manuscript line 441).
* `reciprocity`: the product formula `∏_v (a, b)_v = 1` for `a, b ∈ F^×`. There are no real
  places because `ζ ∈ F`, and the symbol is trivial at complex places.

These properties determine each `(·,·)_v` up to sign, so orthogonal complements do not
depend on the family chosen. -/
structure IsCubicHilbertSymbol (ζ : F) (hs : CubicSymbolFamily F) : Prop where
  zeta_primitive : ζ ^ 2 + ζ + 1 = 0
  bilinear_left : ∀ (v : Place F) (a a' b : (v.adicCompletion F)ˣ),
    hs v (a * a') b = hs v a b + hs v a' b
  bilinear_right : ∀ (v : Place F) (a b b' : (v.adicCompletion F)ˣ),
    hs v a (b * b') = hs v a b + hs v a b'
  norm_criterion : ∀ (v : Place F) (a b : (v.adicCompletion F)ˣ),
    hs v a b = 0 ↔ ∃ x y z : v.adicCompletion F,
      (b : v.adicCompletion F) =
        x ^ 3 + (a : v.adicCompletion F) * y ^ 3 + (a : v.adicCompletion F) ^ 2 * z ^ 3
          - 3 * (a : v.adicCompletion F) * x * y * z
  nondegenerate : ∀ (v : Place F) (a : (v.adicCompletion F)ˣ),
    (∀ b : (v.adicCompletion F)ˣ, hs v a b = 0) →
      ∃ t : v.adicCompletion F, (a : v.adicCompletion F) = t ^ 3
  tame : ∃ ε : ZMod 3, ε ≠ 0 ∧
    ∀ (v : Place F), v.valuation F (3 : F) = 1 →
    ∀ (a b : (v.adicCompletion F)ˣ) (n : ℤ) (k : ZMod 3),
      Valued.v (a : v.adicCompletion F) = 1 →
      Valued.v (b : v.adicCompletion F) = WithZero.coe (Multiplicative.ofAdd (-n)) →
      Valued.v ((a : v.adicCompletion F) ^ ((Ideal.absNorm v.asIdeal - 1) / 3)
        - (algebraMap F (v.adicCompletion F) ζ) ^ k.val) < 1 →
      hs v a b = ε * k * (n : ZMod 3)
  reciprocity : ∀ a b : Fˣ,
    (Function.support fun v : Place F =>
      hs v (toCompletionUnit v a) (toCompletionUnit v b)).Finite ∧
    ∑ᶠ v : Place F, hs v (toCompletionUnit v a) (toCompletionUnit v b) = 0

end CubicSymbol

/-- **Cubic Hilbert symbols and Hilbert reciprocity.** Every number field `F` containing a
primitive cube root of unity `ζ` has a family of local cubic Hilbert symbols with the
properties listed in `IsCubicHilbertSymbol`, including the product formula.

Used in Lemma 2.1 (manuscript line 441, citing Milne, *Class Field Theory*, Ch. III §4 and
Ch. V Example 5.4) and in Theorem 2.3, Step 2 (lines 546–553). Mathlib has no local class
field theory, so the symbol is characterized by its properties. Source not on disk. -/
def CubicHilbertReciprocity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ζ : F), ζ ^ 2 + ζ + 1 = 0 →
    ∃ hs : CubicSymbolFamily F, IsCubicHilbertSymbol F ζ hs

/-- **Local self-annihilation of the 3-isogeny Kummer image** (local Tate duality). At every
finite place `v` of `F ∋ ζ₃` and for every `A ∈ F^×`, the local image
`W_v(A) = δ_φ(E_A(F_v))` is its own exact annihilator under the cubic Hilbert pairing:
`W_v(A)^⊥ = W_v(A)`.

The manuscript derives this in §2.2 (lines 377–393) from Fisher, *The Cassels–Tate pairing
and the Platonic solids*, Lemma 2.4. Source not on disk; this is the consequence the
manuscript states, at all places including `v ∣ 3`. Together with `nondegenerate` it gives
`dim W_v(A) = 1` at `v ∤ 3`, hence the unit and ramified lines of lines 395–415. -/
def ThreeIsogenyLocalDuality : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ζ : F) (hs : CubicSymbolFamily F),
    IsCubicHilbertSymbol F ζ hs →
    ∀ (A : F), A ≠ 0 → ∀ (v : Place F) (b : (v.adicCompletion F)ˣ),
      (∀ c : (v.adicCompletion F)ˣ,
        (c : v.adicCompletion F) ∈ KummerImage (algebraMap F (v.adicCompletion F) A) →
          hs v c b = 0) ↔
        (b : v.adicCompletion F) ∈ KummerImage (algebraMap F (v.adicCompletion F) A)

section FormalGroup

/-- The `k`-th term of the formal logarithm of `y² + By = x³` in the parameter `t = -x/y`:
`C(2k, k) B^k t^{3k+1} / (3k + 1)`.

Derivation (manuscript lines 1296–1309): with `s = -1/y` the curve is `s = t³ + Bs²`, and the
invariant differential is `dt / (1 - 2Bs)`. Since `(1 - 2Bs)² = 1 - 4B(s - Bs²) = 1 - 4Bt³`,
the differential is `(1 - 4Bt³)^{-1/2} dt = ∑ C(2k, k) B^k t^{3k} dt`. So the coefficients
`ω_j` of the manuscript are `ω_{3k} = C(2k, k) B^k` and `ω_j = 0` for `3 ∤ j`, visibly in
`ℤ[B]`. -/
noncomputable def formalLogTerm {L : Type} [Field L] (B t : L) (k : ℕ) : L :=
  (Nat.centralBinom k : L) * B ^ k * t ^ (3 * k + 1) / ((3 * k + 1 : ℕ) : L)

/-- The formal parameter `t_E(P) = -x(P)/y(P)`, with `t_E(O) = 0` (manuscript line 1285). -/
def formalParam {L : Type} [Field L] (B : L) : (markedCurve B).toAffine.Point → L
  | .zero => 0
  | .some x y _ => -x / y

/-- `P` lies in the kernel of reduction at `v`: `P = O` or `v(x(P)) < 0`. -/
def InKernelOfReduction {F : Type} [Field F] [NumberField F] (v : Place F) (B : F) :
    (markedCurve B).toAffine.Point → Prop
  | .zero => True
  | .some x _ _ => 1 < v.valuation F x

end FormalGroup

/-- **Formal group of `y² + By = x³` at a place of good reduction** (Silverman, Ch. IV §§2,
5, 6 and Ch. VII §2). Let `v` be a finite place of a number field `F` with `v(B) = 0` and
`v ∤ 3`, so that `y² + By = x³` has good reduction at `v`. Then:

1. the kernel of reduction is a subgroup of `E_B(F)`;
2. for `P` in it, the formal logarithm series at `t_E(P)` converges in `F_v`;
3. the formal logarithm is additive on the kernel of reduction;
4. for `n ∈ ℤ`, `t_E([n]P) ≡ n t_E(P) (mod t_E(P)²)`, that is,
   `[n](t) = nt + t² g_n(t)` with `g_n` integral.

Used in Theorem 2.3, Step 3 (lines 602–618), Lemma 6.1 and Theorem 6.2 (lines 1322–1357 and
1448–1468), and Theorem 7.1 (lines 1864–1887, citing Silverman IV.2.3(b) and VII.2.2).
Source not on disk. The integrality `ω_j ∈ ℤ[B]` is built into `formalLogTerm`. -/
def FormalLogIntegrality : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (B : F) (v : Place F),
    v.valuation F B = 1 → v.valuation F (3 : F) = 1 →
    (∀ P Q : (markedCurve B).toAffine.Point,
      InKernelOfReduction v B P → InKernelOfReduction v B Q →
        InKernelOfReduction v B (P + Q)) ∧
    (∀ P : (markedCurve B).toAffine.Point, InKernelOfReduction v B P →
      Summable (formalLogTerm (algebraMap F (v.adicCompletion F) B)
        (algebraMap F (v.adicCompletion F) (formalParam B P)))) ∧
    (∀ P Q : (markedCurve B).toAffine.Point,
      InKernelOfReduction v B P → InKernelOfReduction v B Q →
        ∑' k : ℕ, formalLogTerm (algebraMap F (v.adicCompletion F) B)
            (algebraMap F (v.adicCompletion F) (formalParam B (P + Q))) k =
          ∑' k : ℕ, formalLogTerm (algebraMap F (v.adicCompletion F) B)
            (algebraMap F (v.adicCompletion F) (formalParam B P)) k +
          ∑' k : ℕ, formalLogTerm (algebraMap F (v.adicCompletion F) B)
            (algebraMap F (v.adicCompletion F) (formalParam B Q)) k) ∧
    (∀ (n : ℤ) (P : (markedCurve B).toAffine.Point), InKernelOfReduction v B P →
      v.valuation F (formalParam B (n • P) - (n : F) * formalParam B P) ≤
        v.valuation F (formalParam B P) ^ 2)

/-! ## 8. The bundles -/

/-- The theorems imported from the six cited papers. -/
structure PublishedExternalInputs : Prop where
  /-- DPRM: recursively enumerable sets are Diophantine. -/
  dprm : DPRM_REDiophantine
  /-- DPRM corollary: Hilbert's tenth problem over `ℤ` is undecidable. -/
  h10Z : DPRM_H10Z
  /-- Green–Tao, Theorem 1.2. -/
  greenTao : GreenTao_1_2
  /-- Bhargava–Burungale, Lemma 2.2, converse direction. -/
  bb : BB_Lemma_2_2_converse
  /-- Daans, Theorem 5.1. -/
  daans_5_1 : Daans_Theorem_5_1
  /-- Daans, Lemma 5.2, formula `φ₁`. -/
  daans_5_2 : Daans_Lemma_5_2
  /-- Alpöge–Bhargava–Ho–Shnidman, Proposition 3.1. -/
  abhs : ABHS_Proposition_3_1
  /-- Jaswal, Theorem 1.6. -/
  jaswal_1_6 : Jaswal_Theorem_1_6
  /-- Jaswal, Theorem 10.2. -/
  jaswal_10_2 : Jaswal_Theorem_10_2
  /-- Jaswal, Lemma 3.1. -/
  jaswal_3_1 : Jaswal_Lemma_3_1
  /-- Jaswal, Lemma 10.3. -/
  jaswal_10_3 : Jaswal_Lemma_10_3

/-- The classical theorems that the manuscript uses and Mathlib lacks. -/
structure ClassicalMathlibGaps : Prop where
  /-- Chebotarev's density theorem. -/
  chebotarev : Chebotarev
  /-- Infinitely many primes in every ray class. -/
  rayClasses : PrimesInRayClasses
  /-- Mordell–Weil. -/
  mordellWeil : MordellWeil
  /-- Néron–Tate canonical height. -/
  neronTate : NeronTate
  /-- The 3-isogeny Kummer map of `y(y + A) = x³`. -/
  kummerMap : ThreeIsogenyKummerMap
  /-- Local Tate self-annihilation of the Kummer image. -/
  localDuality : ThreeIsogenyLocalDuality
  /-- Cubic Hilbert symbols with the product formula. -/
  cubicReciprocity : CubicHilbertReciprocity
  /-- Formal group of `y² + By = x³` at places of good reduction. -/
  formalLog : FormalLogIntegrality

/-- **The frozen external interface.** Every hypothesis of the end-to-end theorem beyond
Lean's standard axioms. -/
structure ExternalInputs : Prop where
  /-- The six cited papers. -/
  published : PublishedExternalInputs
  /-- The classical theorems absent from Mathlib. -/
  classical : ClassicalMathlibGaps

/-! ## 9. The target statement -/

/-- **Theorem 1.1 of the manuscript** (lines 80–91) for a totally real number field `K`:
there are `r ≥ 1` and `D_K ∈ ℤ[X, Y₁, …, Y_r]` with
`x ∈ ℤ ↔ ∃ y ∈ K^r, D_K(x, y) = 0` for all `x ∈ K`, and Hilbert's tenth problem over `K`,
for polynomials with integer coefficients, is undecidable.

This is the statement of `orchestrator-hub/reports/p1-lean-blueprint.md`, §4.1. The second
conjunct is `¬ ComputablePred (HasFieldSolution K)` with the record unfolded. -/
def Theorem1_1_Statement (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K] :
    Prop :=
  (∃ r : ℕ, 0 < r ∧ ∃ D : MvPolynomial (Fin (r + 1)) ℤ,
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D) ∧
    ¬ ComputablePred (fun p : List (ℤ × List ℕ) => ∃ x : ℕ → K, EvalIntPoly p x = 0)

/-! ## 10. Smoke tests

Everything below is proved, with no hypothesis from the bundle unless it is named. The tests
show that the definitions type-check on concrete objects, that the hypotheses of the imported
statements are satisfiable, and that the elementary parts of the cited lemmas are provable
directly, so they are not imported. -/

section SmokeTests

/-! ### Bhargava–Burungale, Lemma 2.2: the necessity direction -/

/-- If `v_p(c)` is odd, then `s⁴ - c²` is nonzero and has even valuation: the valuations of
`s⁴` and `c²` differ (`H_10r.tex`, line 191). -/
theorem quartic_valuation_even (p : ℕ) [Fact p.Prime] (c s : ℚ) (hc : c ≠ 0)
    (hodd : Odd (padicValRat p c)) :
    s ^ 4 - c ^ 2 ≠ 0 ∧ Even (padicValRat p (s ^ 4 - c ^ 2)) := by
  obtain ⟨k, hk⟩ := hodd
  have hc2 : padicValRat p (-(c ^ 2)) = 2 * padicValRat p c := by
    rw [padicValRat.neg, padicValRat.pow]; norm_num
  have hc2ne : -(c ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hc)
  by_cases hs : s = 0
  · subst hs
    have h0 : (0 : ℚ) ^ 4 - c ^ 2 = -(c ^ 2) := by ring
    rw [h0]
    exact ⟨hc2ne, by rw [hc2]; exact even_two_mul _⟩
  · have hs4 : padicValRat p (s ^ 4) = 4 * padicValRat p s := by
      rw [padicValRat.pow]; norm_num
    have hs4ne : s ^ 4 ≠ 0 := pow_ne_zero 4 hs
    have hval : padicValRat p (s ^ 4) ≠ padicValRat p (-(c ^ 2)) := by
      rw [hs4, hc2]; omega
    have hsum : s ^ 4 + -(c ^ 2) ≠ 0 := by
      intro h0
      apply hval
      have : s ^ 4 = c ^ 2 := by linarith
      rw [padicValRat.neg, this]
    have hadd := padicValRat.add_eq_min (p := p) hsum hs4ne hc2ne hval
    rw [sub_eq_add_neg]
    refine ⟨hsum, ?_⟩
    rw [hadd, hs4, hc2]
    rcases min_choice (4 * padicValRat p s) (2 * padicValRat p c) with h | h <;> rw [h]
    · exact ⟨2 * padicValRat p s, by ring⟩
    · exact even_two_mul _

/-- If equation (2.1) has a rational solution, then every negative valuation of `c` is
even. -/
theorem BB_negative_valuations_even (c s t z : ℚ) (h : BBEquation c s t z) (p : ℕ)
    [Fact p.Prime] (hneg : padicValRat p c < 0) : Even (padicValRat p c) := by
  by_contra hodd
  rw [Int.not_even_iff_odd] at hodd
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hneg
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hneg
  have h1c0 : -c + 1 ≠ 0 := by
    intro h0
    apply hc1
    linarith
  have h1c : padicValRat p (1 - c) = padicValRat p c := by
    have hrw : (1 : ℚ) - c = -c + 1 := by ring
    rw [hrw, padicValRat.add_eq_of_lt h1c0 (neg_ne_zero.mpr hc) one_ne_zero
      (by rw [padicValRat.neg, padicValRat.one]; exact hneg), padicValRat.neg]
  have h1c0' : (1 : ℚ) - c ≠ 0 := by
    intro h0
    apply hc1
    linarith
  obtain ⟨hs0, hse⟩ := quartic_valuation_even p c s hc hodd
  obtain ⟨ht0, hte⟩ := quartic_valuation_even p c t hc hodd
  have hz2 : z ^ 2 ≠ 0 := by
    have hl : (1 - c) * (s ^ 4 - c ^ 2) * (t ^ 4 - c ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1c0' hs0) ht0
    unfold BBEquation at h
    rwa [h] at hl
  have hval : padicValRat p ((1 - c) * (s ^ 4 - c ^ 2) * (t ^ 4 - c ^ 2)) =
      padicValRat p (z ^ 2) := by
    unfold BBEquation at h
    rw [h]
  rw [padicValRat.mul (mul_ne_zero h1c0' hs0) ht0, padicValRat.mul h1c0' hs0, h1c,
    padicValRat.pow] at hval
  obtain ⟨a, ha⟩ := hse
  obtain ⟨b, hb⟩ := hte
  obtain ⟨k, hk⟩ := hodd
  push_cast at hval
  omega

/-- **Bhargava–Burungale, Lemma 2.2, necessity direction** (`H_10r.tex`, lines 166–171):
"If `(1 - c)(s⁴ - c²)(t⁴ - c²) = z²` has a solution in `ℚ`, then `c` has a square
denominator." This direction is elementary, so it is proved here and not imported. -/
theorem BB_Lemma_2_2_necessity (c s t z : ℚ) (h : BBEquation c s t z) :
    HasSquareDenominator c := by
  unfold HasSquareDenominator
  rw [Nat.isSquare_iff_even_factorization]
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  by_cases hdvd : p ∣ c.den
  · have hnum : ¬ (p : ℤ) ∣ c.num := by
      intro hn
      have h1 : p ∣ c.num.natAbs := Int.natCast_dvd.mp hn
      have h2 : p ∣ Nat.gcd c.num.natAbs c.den := Nat.dvd_gcd h1 hdvd
      rw [c.reduced] at h2
      exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
    have hv : padicValRat p c = -(padicValNat p c.den : ℤ) := by
      rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hnum]; ring
    have hpos : 1 ≤ padicValNat p c.den := one_le_padicValNat_of_dvd c.den_nz hdvd
    have heven := BB_negative_valuations_even c s t z h p (by rw [hv]; omega)
    rw [hv, even_neg] at heven
    exact_mod_cast heven
  · rw [padicValNat.eq_zero_of_not_dvd hdvd]
    exact Even.zero

/-! ### The target statement and the bundle -/

/-- `ℚ` is a totally real number field, so the target statement has instances. -/
example : Prop := Theorem1_1_Statement ℚ

/-- The bundle projects to each imported theorem. -/
example (X : ExternalInputs) : DPRM_H10Z := X.published.h10Z

example (X : ExternalInputs) : Jaswal_Theorem_1_6 := X.published.jaswal_1_6

example (X : ExternalInputs) : Chebotarev := X.classical.chebotarev

/-! ### Green–Tao and ABHS in the form the manuscript uses -/

/-- Green–Tao gives one progression of each length (the form used in Proposition 5.4). -/
theorem greenTao_exists (h : GreenTao_1_2) (A : Set ℕ)
    (hA : HasPositiveRelativePrimeDensity A) (k : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ ∀ j : ℕ, j < k → a + j * d ∈ A := by
  obtain ⟨⟨a, d⟩, hd, hj⟩ := (h A hA k).nonempty
  exact ⟨a, d, hd, hj⟩

/-- ABHS Proposition 3.1 with `I = O_F`, as used in §2.4: three elements of prime norm with
`p₁ + βp₂ = p₃` in prescribed unit classes modulo `C`. -/
theorem abhs_unit_ideal (h : ABHS_Proposition_3_1)
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (C : ℕ) (β u₁ u₂ u₃ : 𝓞 F) (hC : 0 < C) (hβ : β ≠ 0) (h2 : (2 : 𝓞 F) ∣ β)
    (h₁ : IsCoprime u₁ (C : 𝓞 F)) (h₂ : IsCoprime u₂ (C : 𝓞 F)) (h₃ : IsCoprime u₃ (C : 𝓞 F))
    (hu : (C : 𝓞 F) ∣ u₁ + β * u₂ - u₃) :
    ∃ p₁ p₂ p₃ : 𝓞 F,
      (Ideal.absNorm (Ideal.span {p₁})).Prime ∧ (Ideal.absNorm (Ideal.span {p₂})).Prime ∧
      (Ideal.absNorm (Ideal.span {p₃})).Prime ∧ p₁ + β * p₂ = p₃ ∧
      (C : 𝓞 F) ∣ p₁ - u₁ ∧ (C : 𝓞 F) ∣ p₂ - u₂ ∧ (C : 𝓞 F) ∣ p₃ - u₃ := by
  obtain ⟨p₁, p₂, p₃, ⟨-, l₁, hl₁, e₁⟩, ⟨-, l₂, hl₂, e₂⟩, ⟨-, l₃, hl₃, e₃⟩, hsum, c₁, c₂, c₃, -⟩ :=
    h F ⊤ C β u₁ u₂ u₃ top_ne_bot hC (sup_top_eq _) hβ h2 h₁ h₂ h₃ hu ∅
  rw [Ideal.absNorm_top, mul_one] at e₁ e₂ e₃
  exact ⟨p₁, p₂, p₃, e₁ ▸ hl₁, e₂ ▸ hl₂, e₃ ▸ hl₃, hsum, c₁, c₂, c₃⟩

/-! ### Daans: the split instance -/

/-- Every element of `K` is the reduced trace of a nonscalar element of reduced norm one in
the split algebra `[0, 1)_K`: take `x = tu + v - 2uv`. -/
theorem daansS_split {K : Type} [Field K] [NumberField K] (t : K) : DaansS (0 : K) 1 t :=
  ⟨0, t, 1, -2, fun h => one_ne_zero h.2.1, by simp [DaansNrd]; ring, by ring⟩

/-- Daans's Theorem 5.1 holds for `Q = Q' = [0, 1)_K`: both sides are all of `K`. So the
imported statement is true, with both sides nonempty, at this instance. -/
theorem daans_5_1_split_instance {K : Type} [Field K] [NumberField K] (x : K) :
    DaansT (0 : K) 1 0 1 x ↔ ∃ y : K, DaansS (0 : K) 1 y ∧ DaansS (0 : K) 1 (x - y) := by
  constructor
  · intro _
    exact ⟨0, daansS_split 0, daansS_split _⟩
  · intro _ w hram
    exact absurd ⟨1, 0, by simp⟩ hram

/-- `[0, 1)_K` is nonreal, so the hypotheses of Theorem 5.1 hold at the split instance. -/
example {K : Type} [Field K] [NumberField K] : DaansNonreal (0 : K) 1 :=
  fun _ => ⟨1, 0, by simp⟩

/-! ### Jaswal: the contact set and the positive tube -/

/-- `γ₃` and `γ₄` are the roots of `a_q z + b_q - q z²`, and `γ₅`, `γ₆` are the roots of
`a_q z + b_q - 4q z²`. So the four roots of `g_q` are contacts (Jaswal, §3.1). -/
theorem jaswalG_contacts_zero (q : ℕ) (hq : 0 < q) :
    ∀ γ ∈ (jaswalContacts q).drop 2, jaswalG (L := ℚ) q γ = 0 := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hD : (q : ℚ) ^ 2 + 3 ≠ 0 := by positivity
  intro γ hγ
  simp only [jaswalContacts, List.drop_succ_cons, List.drop_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hγ
  rcases hγ with rfl | rfl | rfl | rfl <;>
    · simp only [jaswalG, jaswalA, jaswalB, jaswalD, Rat.cast_id]
      rw [div_eq_zero_iff]
      left
      field_simp
      ring

/-- `γ₂` is the zero of `a_q z + b_q`, and `γ₁ = 0` is the pole of `x_q(z)`. -/
theorem jaswal_gamma_two (q : ℕ) (hq : 4 ≤ q) :
    jaswalA q * (-(((q : ℚ) - 1) * ((q : ℚ) + 3)) /
      (((q : ℚ) - 3) * ((q : ℚ) + 1) * jaswalD q)) + jaswalB q = 0 := by
  have hq3 : (q : ℚ) - 3 ≠ 0 := by
    have : (4 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have hD : (q : ℚ) ^ 2 + 3 ≠ 0 := by positivity
  simp only [jaswalA, jaswalB, jaswalD]
  field_simp
  ring

/-- `g_q` is positive on the real ray `z > 1`, for `q ≥ 7`: both quadratic factors are
negative there, because `a_q < 1` and `b_q < 1`. -/
theorem jaswalG_pos_of_one_lt (q : ℕ) (hq : 7 ≤ q) (z : ℝ) (hz : 1 < z) :
    0 < jaswalG q z := by
  have hqQ : (7 : ℚ) ≤ q := by exact_mod_cast hq
  have hqR : (7 : ℝ) ≤ q := by exact_mod_cast hq
  have hA : ((jaswalA q : ℚ) : ℝ) < 1 := by
    have h : jaswalA q < 1 := by
      unfold jaswalA jaswalD
      rw [div_lt_one (by positivity)]
      nlinarith
    exact_mod_cast h
  have hB : ((jaswalB q : ℚ) : ℝ) < 1 := by
    have h : jaswalB q < 1 := by
      unfold jaswalB jaswalD
      rw [div_lt_one (by positivity)]
      nlinarith [sq_nonneg ((q : ℚ) ^ 2)]
    exact_mod_cast h
  have hz0 : 0 < z := by linarith
  have hAz : ((jaswalA q : ℚ) : ℝ) * z < z := mul_lt_of_lt_one_left hz0 hA
  have hqz : 7 * z ^ 2 ≤ (q : ℝ) * z ^ 2 := mul_le_mul_of_nonneg_right hqR (sq_nonneg z)
  have hzz : z < z ^ 2 := by nlinarith
  unfold jaswalG
  apply div_pos
  · apply mul_pos_of_neg_of_neg <;> nlinarith
  · positivity

/-- `g_q` commutes with field embeddings. -/
theorem map_jaswalG {K L : Type} [Field K] [Field L] (φ : K →+* L) (q : ℕ) (z : K) :
    φ (jaswalG q z) = jaswalG q (φ z) := by
  simp [jaswalG, map_ofNat]

/-- **Jaswal, Lemma 3.2(b)** (p. 17): "if `v_q(z - 1) ≥ 1` and `z - 1` is totally positive,
then `z ∈ D`." Proved here, so it is not imported. The manuscript's `z = 1 + Q/ξ` satisfies
both hypotheses (lines 776–778), which also covers Lemma 3.2(c). -/
theorem jaswal_lemma_3_2_b {K : Type} [Field K] [NumberField K] (q : ℕ) (hq : 7 ≤ q)
    (qq : Place K) (z : K) (hv : qq.valuation K (z - 1) < 1) (hpos : TotallyPositive (z - 1)) :
    z ∈ jaswalTube q qq := by
  refine ⟨hv, fun φ => ?_⟩
  rw [map_jaswalG]
  apply jaswalG_pos_of_one_lt q hq
  have := hpos φ
  rw [map_sub, map_one] at this
  linarith

/-- The two-prime form of the same statement, which gives **Jaswal, Lemma 10.4(b)**. -/
theorem jaswal_lemma_10_4_b {K : Type} [Field K] [NumberField K] (q : ℕ) (hq : 7 ≤ q)
    (qq qq' : Place K) (z : K) (hv : qq.valuation K (z - 1) < 1)
    (hv' : qq'.valuation K (z - 1) < 1) (hpos : TotallyPositive (z - 1)) :
    z ∈ jaswalTubeTwo q qq qq' :=
  ⟨hv, hv', (jaswal_lemma_3_2_b q hq qq z hv hpos).2⟩

/-- No place has positive odd contact at `0`: a point of `C_q` contributes nothing to `N_Σ`
at itself. -/
theorem not_hasPositiveOddValuation_zero {K : Type} [Field K] [NumberField K] (w : Place K) :
    ¬ HasPositiveOddValuation w (0 : K) := by
  rintro ⟨n, -, -, h⟩
  simp [ValEqAt] at h

/-! ### The marked curve and the formal logarithm -/

/-- The classes of `1` and `A⁻¹` lie in the Kummer image (the points `O` and `(0, 0)`). -/
example {L : Type} [Field L] (A : L) : (1 : L) ∈ KummerImage A :=
  ⟨1, one_ne_zero, Or.inl (by ring)⟩

example {L : Type} [Field L] (A : L) (hA : A ≠ 0) : A⁻¹ ∈ KummerImage A :=
  ⟨1, one_ne_zero, Or.inr (Or.inl (by field_simp))⟩

/-- The formal logarithm starts with `t`. -/
example {L : Type} [Field L] (B t : L) : formalLogTerm B t 0 = t := by
  simp [formalLogTerm]

/-- The coefficients `C(2k, k)` are those of `(1 - 4u)^{-1/2}`: the series squares to
`∑ 4^k u^k = (1 - 4u)⁻¹`. Checked for `k < 8`. -/
example : ∀ k < 8, ∑ i ∈ Finset.range (k + 1), Nat.centralBinom i * Nat.centralBinom (k - i)
    = 4 ^ k := by
  decide

end SmokeTests

/-! ### Axiom audit

Each line below must list only `propext`, `Classical.choice` and `Quot.sound`. -/

#print axioms ExternalInputs
#print axioms Theorem1_1_Statement
#print axioms BB_Lemma_2_2_necessity
#print axioms greenTao_exists
#print axioms abhs_unit_ideal
#print axioms daans_5_1_split_instance
#print axioms jaswalG_contacts_zero
#print axioms jaswal_gamma_two
#print axioms jaswal_lemma_3_2_b
#print axioms jaswal_lemma_10_4_b

end TotallyRealH10.External
