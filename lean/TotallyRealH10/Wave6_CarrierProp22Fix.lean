import TotallyRealH10.Wave4_FinalAssembly

set_option autoImplicit false

/-!
# Wave 6: Proposition 2.2 Step 1 fix (`carrierProp22`) and unconditional elimination of `PrimeToSixTorsionFree`

This module resolves two major items of Workstream 3A:

1. **Fixes the Wave 3 Step 1 bug caught by `Wave5_SelmerAndFrobenius`:**
   `Wave3_CarrierAndFrobenius.step1_of_prime` chose `ρ` via an arbitrary CRT single-place mark and
   imposed global congruences `m₁ ≡ k`, `n₁ ≡ 1`, `l₁ ≡ -1 (mod C)` without splitting `p_* ≡ 1 (mod 24)`.
   That breaks BOTH Proposition 2.2 (`dim S(ρ) ≤ 1`) AND Step 2 (`m₁ n₁ l₁` must be a local cube at
   every `v ∣ C` while `ev_{(m₁)}([ρ]) ≠ 0` by two-place reciprocity between `a ∣ p_*` and `(m₁)`).
   Here we rebuild Step 1 faithfully on a `Prop22Datum` (`p_* ≡ 1 (mod 24)`, unramified degree-1
   place `a ∣ p_*`, `ρ` with single-place mark at `a` and `dim S(ρ) ≤ 1`) using the paper's exact
   2-factor CRT residues modulo `C = 54 p_* |N ρ|`:
   * at `a`: `m₁ ≡ t_*`, `n₁ ≡ -t_*`, `l₁ ≡ t_*` (for a cubic nonresidue `t_*` mod `p_*`);
   * at all other `v ∣ C`: `m₁ ≡ 1`, `n₁ ≡ 1`, `l₁ ≡ -1`.
   We prove in pure Mathlib + `ExternalInputs`:
   * `exists_cube_of_sub_one_lt_three_sq`: Newton–Hensel local cube criterion in `v.adicCompletion F`
     for ALL places `v` (including `v ∣ 3`);
   * `m₁ * n₁ * l₁` is a local cube in `F_v^×` at every `v ∣ C`, so `KummerImage (B_v) = KummerImage (ρ_v)`
     at every `v ∣ C`;
   * `not_localCube_rho_at_m1`: by two-place cubic Hilbert reciprocity on `(m₁, ρ)` between `a` and
     `(m₁)`, `ρ` is NOT a local cube at `(m₁)`, discharging `r₀ = dim (im ev) ≥ 1` automatically;
   * `selmerUpperBound_prop22` and `step2_rank_two_prop22`: `dim S(B) ≤ 2` and `finrank ℤ E_B(F) = 2`
     on the corrected carrier `carrierProp22`.

2. **Unconditionally proves `PrimeToThreeTorsionFree` and `PrimeToSixTorsionFree` from
   `External.FormalLogIntegrality` alone** (implementing the manuscript's Step 3 ramified
   `L = F(B^{1/3})` Galois-action argument globally over the number field `L`):
   * At any finite place `v ∤ 3` of `F ∋ ζ₃` with `v(B) = 1`, adjoining `β = B^{1/3}` gives a
     degree-3 number field `L/F` totally ramified (`e = 3, f = 1`) at the unique place `w ∣ v`.
   * The `F`-automorphism `γ(β) = ζ β` acts trivially on the residue field `𝓞 L ⧸ w` (`w(γ u - u) < 1`
     whenever `w(u) ≤ 1`), while under the scaling `ψ : E_B(F) ↪ E_1(L)` we have `γ(x(ψ P)) = ζ x(ψ P)`.
   * For any prime `p ≠ 3` with `v(p) = 1`, `torsion_dichotomy_general` (from `FormalLogIntegrality`)
     on `E_1/L` at `w` forces `x(ψ P) = 0` or `w(x(ψ P)) = 1`; the latter contradicts
     `w((ζ - 1) x(ψ P)) = 1` vs `w(γ u - u) < 1`, and the former forces `3 • P = 0`, hence `P = 0`.
   * Applying this at TWO places with `v(B) = 1` above distinct rational primes (namely `(m₁)` and
     `(n₁)`, which always satisfy `N(m₁) ≠ N(n₁)`!) eliminates `PrimeToSixTorsionFree` and
     `PrimeToThreeTorsionFree` COMPLETELY on both `carrierProp22` and `Wave3.carrierOf`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace TotallyRealH10.Wave6_CarrierProp22Fix

open NumberField IsDedekindDomain Polynomial
open TotallyRealH10.External
open TotallyRealH10.Sec2_FieldSetupGenuine
open TotallyRealH10.Sec2_MarkedCurvePoints
open TotallyRealH10.Sec2_SelmerLinearAlgebra
open TotallyRealH10.Sec3_MarkedDetection
open TotallyRealH10.Wave3_CarrierAndFrobenius

/-! ## Section 1: Newton–Hensel local cube criterion in `v.adicCompletion F` -/

section LocalCubeNewton

variable {F : Type} [Field F] [NumberField F]

instance instCharZeroAdicCompletion (v : Place F) : CharZero (v.adicCompletion F) :=
  charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective

/-- In `ℤᵐ⁰`, strict inequality `a < b` (with `b ≠ 0`) implies `a ≤ b * exp (-1)`. -/
theorem withZero_le_mul_exp_neg_one_of_lt {a b : WithZero (Multiplicative ℤ)}
    (hb : b ≠ 0) (hab : a < b) : a ≤ b * WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_le
  · obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
    obtain ⟨w, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [WithZero.coe_lt_coe] at hab
    have hlt : Multiplicative.toAdd u < Multiplicative.toAdd w := hab
    change WithZero.coe u ≤ WithZero.coe (w * Multiplicative.ofAdd (-1 : ℤ))
    rw [WithZero.coe_le_coe]
    show Multiplicative.toAdd u ≤ Multiplicative.toAdd w + (-1 : ℤ)
    omega

/-- `Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x`. -/
theorem valued_algebraMap (v : Place F) (x : F) :
    Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

/-- `Valued.v (3 : v.adicCompletion F) ≤ 1` for every finite place `v`. -/
theorem valued_three_le_one (v : Place F) :
    Valued.v (3 : v.adicCompletion F) ≤ 1 := by
  have h3 : (3 : v.adicCompletion F) = algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F 3) := by
    rw [map_ofNat, map_ofNat]
  rw [h3, valued_algebraMap]
  exact v.valuation_le_one 3

/-- `Valued.v (3 : v.adicCompletion F) ≠ 0` in characteristic zero. -/
theorem valued_three_ne_zero (v : Place F) :
    Valued.v (3 : v.adicCompletion F) ≠ 0 := by
  rw [Valuation.ne_zero_iff]
  norm_num

/-- Newton iteration step for `X³ - z = 0` in a field. -/
private noncomputable def cubeNewtonStep {L : Type*} [Field L] (z : L) (x : L) : L :=
  x - (x ^ 3 - z) / (3 * x ^ 2)

/-- Newton iteration sequence starting at `1` for `X³ - z = 0`. -/
private noncomputable def cubeNewtonSeq {L : Type*} [Field L] (z : L) : ℕ → L
  | 0 => 1
  | n + 1 => cubeNewtonStep z (cubeNewtonSeq z n)

/-- **Newton–Hensel local cube criterion** in `v.adicCompletion F` (valid at ALL finite places `v`,
both tame `v ∤ 3` and wild `v ∣ 3`): if `Valued.v (z - 1) < Valued.v (3)²`, then `z` is a cube in
`v.adicCompletion F`. -/
theorem exists_cube_of_sub_one_lt_three_sq (v : Place F) {z : v.adicCompletion F}
    (hz : Valued.v (z - 1) < Valued.v (3 : v.adicCompletion F) ^ 2) :
    ∃ w : v.adicCompletion F, w ^ 3 = z := by
  set c : WithZero (Multiplicative ℤ) := Valued.v (3 : v.adicCompletion F) with hc_def
  set δ : WithZero (Multiplicative ℤ) := WithZero.exp (-1 : ℤ) with hδ_def
  have hc0 : c ≠ 0 := valued_three_ne_zero v
  have hc1 : c ≤ 1 := valued_three_le_one v
  have hδ1 : δ < 1 := by
    rw [hδ_def, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hδ_le : δ ≤ 1 := hδ1.le
  have hz0 : Valued.v (1 - z) ≤ c ^ 2 * δ := by
    rw [show (1 : v.adicCompletion F) - z = -(z - 1) by ring, Valuation.map_neg]
    exact withZero_le_mul_exp_neg_one_of_lt (pow_ne_zero 2 hc0) hz
  have hdiv_c : ∀ {a b : WithZero (Multiplicative ℤ)}, a ≤ c ^ 2 * b → a / c ≤ c * b := by
    intro a b hab
    rw [div_eq_mul_inv]
    calc a * c⁻¹ ≤ (c ^ 2 * b) * c⁻¹ := mul_le_mul_of_nonneg_right hab zero_le
      _ = (c * c⁻¹) * (c * b) := by rw [pow_two]; ac_rfl
      _ = c * b := by rw [mul_inv_cancel₀ hc0, one_mul]
  have hinv : ∀ n : ℕ,
      Valued.v (cubeNewtonSeq z n - 1) < 1 ∧
      Valued.v (cubeNewtonSeq z n ^ 3 - z) ≤ c ^ 2 * δ ^ (2 ^ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [cubeNewtonSeq], ?_⟩
      simpa [cubeNewtonSeq] using hz0
    | succ n ih =>
      obtain ⟨hx1, hfx⟩ := ih
      set x := cubeNewtonSeq z n
      have hvx : Valued.v x = 1 := by
        have h : Valued.v (1 + (x - 1)) = Valued.v (1 : v.adicCompletion F) :=
          Valuation.map_add_eq_of_lt_left _ (by rwa [map_one])
        simpa [add_sub_cancel] using h
      have hx0 : x ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [hvx]; exact one_ne_zero)
      have h30 : (3 : v.adicCompletion F) ≠ 0 := by norm_num
      set h := -((x ^ 3 - z) / (3 * x ^ 2)) with hh_def
      have hstep : cubeNewtonSeq z (n + 1) = x + h := by
        simp only [cubeNewtonSeq, cubeNewtonStep, hh_def, x]
        ring
      have hvh : Valued.v h ≤ c * δ ^ (2 ^ n) := by
        rw [hh_def, Valuation.map_neg, map_div₀, map_mul, map_pow, hvx, one_pow, mul_one]
        exact hdiv_c hfx
      have hδpow_lt : δ ^ (2 ^ n) < 1 :=
        pow_lt_one₀ zero_le hδ1 (pow_ne_zero n (by norm_num))
      have hvh_lt : Valued.v h < 1 :=
        lt_of_le_of_lt hvh (by
          calc c * δ ^ (2 ^ n) ≤ 1 * δ ^ (2 ^ n) := mul_le_mul_of_nonneg_right hc1 zero_le
            _ = δ ^ (2 ^ n) := one_mul _
            _ < 1 := hδpow_lt)
      refine ⟨?_, ?_⟩
      · rw [hstep, show x + h - 1 = (x - 1) + h by ring]
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx1 hvh_lt)
      · have hcube : (x + h) ^ 3 - z = h ^ 2 * (3 * x + h) := by
          have h3x2 : (3 * x ^ 2) ≠ 0 := mul_ne_zero h30 (pow_ne_zero 2 hx0)
          have hmul : 3 * x ^ 2 * h = -(x ^ 3 - z) := by
            rw [hh_def, mul_neg, mul_div_cancel₀ _ h3x2]
          linear_combination hmul
        rw [hstep, hcube, map_mul, map_pow]
        have h3xh : Valued.v (3 * x + h) ≤ c := by
          refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_mul, hvx, mul_one]
          · exact hvh.trans (by
              calc c * δ ^ (2 ^ n) ≤ c * 1 := mul_le_mul_of_nonneg_left hδpow_lt.le zero_le
                _ = c := mul_one c)
        have hvh2 : Valued.v h ^ 2 ≤ c ^ 2 * δ ^ (2 ^ (n + 1)) := by
          calc Valued.v h ^ 2 ≤ (c * δ ^ (2 ^ n)) ^ 2 := pow_le_pow_left' hvh 2
            _ = c ^ 2 * (δ ^ (2 ^ n)) ^ 2 := mul_pow _ _ _
            _ = c ^ 2 * δ ^ (2 ^ (n + 1)) := by rw [← pow_mul, ← pow_succ]
        calc Valued.v h ^ 2 * Valued.v (3 * x + h)
            ≤ (c ^ 2 * δ ^ (2 ^ (n + 1))) * c := mul_le_mul' hvh2 h3xh
          _ ≤ (c ^ 2 * δ ^ (2 ^ (n + 1))) * 1 := mul_le_mul_of_nonneg_left hc1 zero_le
          _ = c ^ 2 * δ ^ (2 ^ (n + 1)) := mul_one _
  have hstep_bound : ∀ n : ℕ,
      Valued.v (cubeNewtonSeq z (n + 1) - cubeNewtonSeq z n) ≤ c * δ ^ (2 ^ n) := by
    intro n
    obtain ⟨hx1, hfx⟩ := hinv n
    set x := cubeNewtonSeq z n
    have hvx : Valued.v x = 1 := by
      have h : Valued.v (1 + (x - 1)) = Valued.v (1 : v.adicCompletion F) :=
        Valuation.map_add_eq_of_lt_left _ (by rwa [map_one])
      simpa [add_sub_cancel] using h
    have hsub : cubeNewtonSeq z (n + 1) - x = -((x ^ 3 - z) / (3 * x ^ 2)) := by
      simp only [cubeNewtonSeq, cubeNewtonStep, x]; ring
    rw [hsub, Valuation.map_neg, map_div₀, map_mul, map_pow, hvx, one_pow, mul_one]
    exact hdiv_c hfx
  have hdiff_bound : ∀ m n : ℕ, m ≤ n →
      Valued.v (cubeNewtonSeq z n - cubeNewtonSeq z m) ≤ c * δ ^ (2 ^ m) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      rw [show cubeNewtonSeq z (k + 1) - cubeNewtonSeq z m =
          (cubeNewtonSeq z (k + 1) - cubeNewtonSeq z k) +
          (cubeNewtonSeq z k - cubeNewtonSeq z m) by ring]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ih)
      refine (hstep_bound k).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
      exact pow_le_pow_right_of_le_one' hδ_le (Nat.pow_le_pow_right (by norm_num) hmk)
  have hpow_lt : ∀ (b : WithZero (Multiplicative ℤ)), b ≠ 0 →
      ∃ N : ℕ, δ ^ (2 ^ N) < b := by
    intro b hb
    obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
    let k : ℤ := Multiplicative.toAdd g
    refine ⟨k.natAbs + 1, ?_⟩
    rw [hδ_def, ← WithZero.exp_nsmul]
    show WithZero.coe (Multiplicative.ofAdd ((2 ^ (k.natAbs + 1) : ℕ) • (-1 : ℤ))) < WithZero.coe g
    rw [WithZero.coe_lt_coe]
    show ((2 ^ (k.natAbs + 1) : ℕ) • (-1 : ℤ)) < k
    have h2 : k.natAbs + 1 < 2 ^ (k.natAbs + 1) := Nat.lt_two_pow_self
    simp only [nsmul_eq_mul, mul_neg, mul_one]
    omega
  have hcauchy : CauchySeq (cubeNewtonSeq z) := by
    rw [cauchySeq_iff]
    intro s hs
    rw [(Valued.hasBasis_uniformity (v.adicCompletion F) (WithZero (Multiplicative ℤ))).mem_iff] at hs
    obtain ⟨γ, -, hγs⟩ := hs
    have hγne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
      simp [Units.ne_zero]
    obtain ⟨N, hN⟩ := hpow_lt _ hγne
    refine ⟨N, fun m hm n hn => hγs ?_⟩
    change Valued.v.restrict (cubeNewtonSeq z n - cubeNewtonSeq z m) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    rcases le_total m n with hle | hle
    · calc Valued.v (cubeNewtonSeq z n - cubeNewtonSeq z m)
          ≤ c * δ ^ (2 ^ m) := hdiff_bound m n hle
        _ ≤ 1 * δ ^ (2 ^ m) := mul_le_mul_of_nonneg_right hc1 zero_le
        _ = δ ^ (2 ^ m) := one_mul _
        _ ≤ δ ^ (2 ^ N) := pow_le_pow_right_of_le_one' hδ_le (Nat.pow_le_pow_right (by norm_num) hm)
        _ < _ := hN
    · rw [← Valuation.map_neg, neg_sub]
      calc Valued.v (cubeNewtonSeq z m - cubeNewtonSeq z n)
          ≤ c * δ ^ (2 ^ n) := hdiff_bound n m hle
        _ ≤ 1 * δ ^ (2 ^ n) := mul_le_mul_of_nonneg_right hc1 zero_le
        _ = δ ^ (2 ^ n) := one_mul _
        _ ≤ δ ^ (2 ^ N) := pow_le_pow_right_of_le_one' hδ_le (Nat.pow_le_pow_right (by norm_num) hn)
        _ < _ := hN
  obtain ⟨w, hw⟩ := CompleteSpace.complete hcauchy
  refine ⟨w, ?_⟩
  have h1 : Filter.Tendsto (fun n => cubeNewtonSeq z n ^ 3 - z) Filter.atTop (nhds (w ^ 3 - z)) :=
    (Filter.Tendsto.pow hw 3).sub tendsto_const_nhds
  have h2 : Filter.Tendsto (fun n => cubeNewtonSeq z n ^ 3 - z) Filter.atTop (nhds 0) := by
    rw [(Valued.hasBasis_nhds_zero (v.adicCompletion F) (WithZero (Multiplicative ℤ))).tendsto_right_iff]
    intro γ _
    have hγne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
      simp [Units.ne_zero]
    obtain ⟨N, hN⟩ := hpow_lt _ hγne
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    change Valued.v.restrict (cubeNewtonSeq z n ^ 3 - z) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    calc Valued.v (cubeNewtonSeq z n ^ 3 - z)
        ≤ c ^ 2 * δ ^ (2 ^ n) := (hinv n).2
      _ ≤ 1 * δ ^ (2 ^ n) := mul_le_mul_of_nonneg_right (by
          calc c ^ 2 ≤ 1 ^ 2 := pow_le_pow_left' hc1 2
            _ = 1 := one_pow 2) zero_le
      _ = δ ^ (2 ^ n) := one_mul _
      _ ≤ δ ^ (2 ^ N) := pow_le_pow_right_of_le_one' hδ_le (Nat.pow_le_pow_right (by norm_num) hn)
      _ < _ := hN
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)

/-- If `27 ∣ C` and `C ∣ a - u₀^3` with `u₀` a `v`-unit at a place `v ∣ C`, then `a` is a cube in
`v.adicCompletion F`. -/
theorem isCube_in_completion_of_dvd_sub_cube {C : ℕ} (h27 : 27 ∣ C) {a u₀ : 𝓞 F}
    (v : Place F) (hvC : ((C : ℤ) : 𝓞 F) ∈ v.asIdeal) (hu₀ : u₀ ∉ v.asIdeal)
    (hdvd : (C : 𝓞 F) ∣ a - u₀ ^ 3) :
    ∃ w : v.adicCompletion F, w ^ 3 = algebraMap F (v.adicCompletion F) (a : F) := by
  have hu0F : (u₀ : F) ≠ 0 := by
    intro h
    apply hu₀
    have : u₀ = 0 := by exact_mod_cast h
    rw [this]; exact v.asIdeal.zero_mem
  have hvu0 : v.valuation F (u₀ : F) = 1 := valuation_eq_one_of_not_mem v hu₀
  set zF : F := (a : F) / (u₀ : F) ^ 3
  have hdiff : v.valuation F (zF - 1) ≤ v.valuation F (C : F) := by
    obtain ⟨q, hq⟩ := hdvd
    have hqF : (a : F) - (u₀ : F) ^ 3 = (C : F) * (q : F) := by
      have := congrArg (algebraMap (𝓞 F) F) hq
      simpa using this
    have hz1 : zF - 1 = (C : F) * (q : F) / (u₀ : F) ^ 3 := by
      simp only [zF]; field_simp [pow_ne_zero 3 hu0F]; exact hqF
    rw [hz1, map_div₀, map_mul, map_pow, hvu0, one_pow, div_one]
    calc v.valuation F (C : F) * v.valuation F (q : F)
        ≤ v.valuation F (C : F) * 1 := mul_le_mul_of_nonneg_left (v.valuation_le_one q) zero_le
      _ = v.valuation F (C : F) := mul_one _
  have hvC_lt : v.valuation F (C : F) < v.valuation F (3 : F) ^ 2 := by
    obtain ⟨m, hm⟩ := h27
    have hC3 : v.valuation F (C : F) ≤ v.valuation F (3 : F) ^ 3 := by
      have hCast : (C : F) = (3 : F) ^ 3 * (m : F) := by
        rw [hm]; push_cast; ring
      rw [hCast, map_mul]
      calc v.valuation F ((3 : F) ^ 3) * v.valuation F (m : F)
          ≤ v.valuation F ((3 : F) ^ 3) * 1 := mul_le_mul_of_nonneg_left (by
            have : (m : F) = algebraMap (𝓞 F) F (m : 𝓞 F) := by rw [map_natCast]
            rw [this]; exact v.valuation_le_one _) zero_le
        _ = v.valuation F (3 : F) ^ 3 := by rw [mul_one, map_pow]
    have h3le : v.valuation F (3 : F) ≤ 1 := by
      have : (3 : F) = algebraMap (𝓞 F) F 3 := by rw [map_ofNat]
      rw [this]; exact v.valuation_le_one 3
    rcases h3le.lt_or_eq with h3lt | h3eq
    · refine lt_of_le_of_lt hC3 ?_
      rw [pow_succ]
      have h3sq0 : 0 < v.valuation F (3 : F) ^ 2 := by
        have hne : v.valuation F (3 : F) ≠ 0 := by
          rw [Valuation.ne_zero_iff]; norm_num
        exact zero_lt_iff.mpr (pow_ne_zero 2 hne)
      simpa using mul_lt_mul_of_pos_left h3lt h3sq0
    · rw [h3eq, one_pow]
      have hCcast : (C : F) = algebraMap (𝓞 F) F ((C : ℤ) : 𝓞 F) := by
        rw [map_intCast, Int.cast_natCast]
      rw [hCcast, HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact hvC
  have hz_lt : Valued.v (algebraMap F (v.adicCompletion F) zF - 1) <
      Valued.v (3 : v.adicCompletion F) ^ 2 := by
    have hL : Valued.v (algebraMap F (v.adicCompletion F) zF - 1) = v.valuation F (zF - 1) := by
      rw [← map_one (algebraMap F (v.adicCompletion F)), ← map_sub, valued_algebraMap]
    have hR : Valued.v (3 : v.adicCompletion F) = v.valuation F (3 : F) := by
      rw [show (3 : v.adicCompletion F) = algebraMap F (v.adicCompletion F) (3 : F) by rw [map_ofNat],
        valued_algebraMap]
    rw [hL, hR]
    exact lt_of_le_of_lt hdiff hvC_lt
  obtain ⟨w, hw⟩ := exists_cube_of_sub_one_lt_three_sq v hz_lt
  refine ⟨w * algebraMap F (v.adicCompletion F) (u₀ : F), ?_⟩
  rw [mul_pow, hw, ← map_pow, ← map_mul]
  congr 1
  simp only [zF]
  field_simp [pow_ne_zero 3 hu0F]

/-- **Cubic scaling invariance of `KummerImage`** over any field: multiplying `A` by a nonzero cube
leaves `KummerImage A` unchanged (via `(x, y) ↦ (c² x, c³ y)`). -/
theorem kummerImage_mul_cube {L : Type} [Field L] {A c : L} (hc : c ≠ 0) :
    KummerImage (A * c ^ 3) = KummerImage A := by
  ext d
  constructor
  · rintro ⟨t, ht, h1 | h2 | ⟨x, y, hy, heq, rfl⟩⟩
    · exact ⟨t, ht, Or.inl h1⟩
    · refine ⟨t / c, div_ne_zero ht hc, Or.inr (Or.inl ?_)⟩
      rw [div_pow, eq_div_iff (pow_ne_zero 3 hc)]
      linear_combination h2
    · refine ⟨c * t, mul_ne_zero hc ht, Or.inr (Or.inr ⟨x / c ^ 2, y / c ^ 3,
        div_ne_zero hy (pow_ne_zero 3 hc), ?_, ?_⟩)⟩
      · field_simp [hc]
        linear_combination heq
      · field_simp [hc]
  · rintro ⟨t, ht, h1 | h2 | ⟨x, y, hy, heq, rfl⟩⟩
    · exact ⟨t, ht, Or.inl h1⟩
    · refine ⟨t * c, mul_ne_zero ht hc, Or.inr (Or.inl ?_)⟩
      rw [mul_pow]
      linear_combination c ^ 3 * h2
    · refine ⟨t / c, div_ne_zero ht hc, Or.inr (Or.inr ⟨c ^ 2 * x, c ^ 3 * y,
        mul_ne_zero (pow_ne_zero 3 hc) hy, ?_, ?_⟩)⟩
      · linear_combination c ^ 6 * heq
      · field_simp [hc]

end LocalCubeNewton

/-! ## Section 2: Genuine `φ`-Selmer group, cubic Hilbert reciprocity, and comparison -/

section SelmerAndReciprocity

variable {F : Type} [Field F] [NumberField F]

/-- Local `φ`-Selmer conditions at every finite place `v` of `F`. -/
def SelmerCond (A : F) (u : Fˣ) : Prop :=
  ∀ v : Place F, algebraMap F (v.adicCompletion F) (u : F) ∈
    KummerImage (algebraMap F (v.adicCompletion F) A)

theorem mem_kummerImage_iff' {L : Type} [Field L] [CharZero L] [DecidableEq L] {A : L}
    (hA : A ≠ 0) (c : L) :
    c ∈ KummerImage A ↔
      ∃ (P : (markedCurve A).toAffine.Point) (t : L), t ≠ 0 ∧ c = kummerRep A P * t ^ 3 := by
  constructor
  · rintro ⟨t, ht, h | h | ⟨x, y, hy, heq, rfl⟩⟩
    · exact ⟨0, t, ht, by rw [h]; simp [kummerRep]⟩
    · refine ⟨.some 0 0 (model_nonsingular hA (by simp)), t, ht, ?_⟩
      simp only [kummerRep, ↓reduceIte]
      field_simp
      linear_combination h
    · refine ⟨.some x y (model_nonsingular hA heq), t, ht, ?_⟩
      simp [kummerRep, hy]
  · rintro ⟨P, t, ht, rfl⟩
    cases P with
    | zero => exact ⟨t, ht, Or.inl (by simp [kummerRep])⟩
    | some x y h =>
      by_cases hy : y = 0
      · refine ⟨t, ht, Or.inr (Or.inl ?_)⟩
        simp only [kummerRep, hy, ↓reduceIte]
        field_simp
      · have heq : y * (y + A) = x ^ 3 := (model_equation A x y).1 h.1
        exact ⟨t, ht, Or.inr (Or.inr ⟨x, y, hy, heq, by simp [kummerRep, hy]⟩)⟩

theorem one_mem_kummerImage' {L : Type} [Field L] (A : L) : (1 : L) ∈ KummerImage A :=
  ⟨1, one_ne_zero, Or.inl (by ring)⟩

theorem self_mem_kummerImage {L : Type} [Field L] {A : L} (hA : A ≠ 0) : A ∈ KummerImage A :=
  ⟨-1, by norm_num, Or.inr (Or.inr ⟨0, -A, neg_ne_zero.mpr hA, by ring, by ring⟩)⟩

theorem mul_cube_mem_kummerImage' {L : Type} [Field L] [CharZero L] {A : L} (hA : A ≠ 0)
    {c s : L} (hc : c ∈ KummerImage A) (hs : s ≠ 0) : c * s ^ 3 ∈ KummerImage A := by
  classical
  obtain ⟨P, t, ht, rfl⟩ := (mem_kummerImage_iff' hA c).1 hc
  exact (mem_kummerImage_iff' hA _).2 ⟨P, t * s, mul_ne_zero ht hs, by ring⟩

theorem mul_mem_kummerImage' {L : Type} [Field L] (hK : ThreeIsogenyKummerMap) [CharZero L]
    {ζ A : L} (hz : ζ ^ 2 + ζ + 1 = 0) (hA : A ≠ 0) {c d : L}
    (hc : c ∈ KummerImage A) (hd : d ∈ KummerImage A) : c * d ∈ KummerImage A := by
  classical
  obtain ⟨P, t, ht, rfl⟩ := (mem_kummerImage_iff' hA c).1 hc
  obtain ⟨Q, u, hu, rfl⟩ := (mem_kummerImage_iff' hA d).1 hd
  obtain ⟨w, hw, hPQ⟩ := (hK L ζ A hz hA).1 P Q
  refine (mem_kummerImage_iff' hA _).2 ⟨P + Q, t * u / w, div_ne_zero (mul_ne_zero ht hu) hw, ?_⟩
  rw [hPQ]; field_simp

theorem inv_mem_kummerImage' {L : Type} [Field L] (hK : ThreeIsogenyKummerMap) [CharZero L]
    {ζ A : L} (hz : ζ ^ 2 + ζ + 1 = 0) (hA : A ≠ 0) {c : L} (hc : c ∈ KummerImage A) :
    c⁻¹ ∈ KummerImage A := by
  classical
  obtain ⟨P, t, ht, rfl⟩ := (mem_kummerImage_iff' hA c).1 hc
  obtain ⟨w, hw, hP⟩ := (hK L ζ A hz hA).1 P (-P)
  rw [add_neg_cancel] at hP
  have h0 : kummerRep A (0 : (markedCurve A).toAffine.Point) = 1 := rfl
  rw [h0] at hP
  have hrP : kummerRep A P ≠ 0 := by
    cases P with
    | zero => exact one_ne_zero
    | some x y h =>
      change (if y = 0 then A⁻¹ else y) ≠ 0
      split_ifs with hy
      · exact inv_ne_zero hA
      · exact hy
  refine (mem_kummerImage_iff' hA _).2 ⟨-P, w / t, div_ne_zero hw ht, ?_⟩
  field_simp [hrP, ht, hw]
  linear_combination hP

theorem map_zeta_eq' {ζ : F} (hz : ζ ^ 2 + ζ + 1 = 0) (v : Place F) :
    (algebraMap F (v.adicCompletion F) ζ) ^ 2 + algebraMap F (v.adicCompletion F) ζ + 1 = 0 := by
  have := congrArg (algebraMap F (v.adicCompletion F)) hz
  simpa using this

/-- The genuine `φ`-Selmer group `S(A) ⊆ F^×/F^{×3}`. -/
noncomputable def selmerGroup (hK : ThreeIsogenyKummerMap) {ζ : F} (hz : ζ ^ 2 + ζ + 1 = 0)
    (A : F) (hA : A ≠ 0) : AddSubgroup (CubeClass F) where
  carrier := {g | ∃ u : Fˣ, cubeClass u = g ∧ SelmerCond A u}
  zero_mem' := ⟨1, rfl, fun v => by simpa using one_mem_kummerImage' _⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl, hu⟩ ⟨u', rfl, hu'⟩
    refine ⟨u * u', cubeClass_mul u u', fun v => ?_⟩
    have hAv : algebraMap F (v.adicCompletion F) A ≠ 0 := by simpa using hA
    simpa using mul_mem_kummerImage' hK (map_zeta_eq' hz v) hAv (hu v) (hu' v)
  neg_mem' := by
    rintro _ ⟨u, rfl, hu⟩
    refine ⟨u⁻¹, ?_, fun v => ?_⟩
    · change Additive.ofMul (QuotientGroup.mk' _ u⁻¹) = -Additive.ofMul (QuotientGroup.mk' _ u)
      rw [map_inv, ofMul_inv]
    · have hAv : algebraMap F (v.adicCompletion F) A ≠ 0 := by simpa using hA
      simpa using inv_mem_kummerImage' hK (map_zeta_eq' hz v) hAv (hu v)

/-- The `φ`-Selmer group as an `𝔽₃`-subspace of `F^×/F^{×3}`. -/
noncomputable def selmerSubmodule (hK : ThreeIsogenyKummerMap) {ζ : F} (hz : ζ ^ 2 + ζ + 1 = 0)
    (A : F) (hA : A ≠ 0) : Submodule (ZMod 3) (CubeClass F) :=
  AddSubgroup.toZModSubmodule 3 (selmerGroup hK hz A hA)

theorem mem_selmerSubmodule_iff (hK : ThreeIsogenyKummerMap) {ζ : F} (hz : ζ ^ 2 + ζ + 1 = 0)
    {A : F} (hA : A ≠ 0) (u : Fˣ) :
    cubeClass u ∈ selmerSubmodule hK hz A hA ↔ SelmerCond A u := by
  change cubeClass u ∈ selmerGroup hK hz A hA ↔ _
  refine ⟨?_, fun h => ⟨u, rfl, h⟩⟩
  rintro ⟨u', hu'u, hu'⟩ v
  have hmk : QuotientGroup.mk' (powMonoidHom 3 : Fˣ →* Fˣ).range u' =
      QuotientGroup.mk' (powMonoidHom 3 : Fˣ →* Fˣ).range u := hu'u
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hmk
  obtain ⟨t, ht⟩ := hmk
  have hu : (u : F) = (u' : F) * (t : F) ^ 3 := by
    have := congrArg Units.val ht
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul] at this
    rw [this]; simp
  have hAv : algebraMap F (v.adicCompletion F) A ≠ 0 := by simpa using hA
  rw [hu, map_mul, map_pow]
  exact mul_cube_mem_kummerImage' hAv (hu' v) (by simp)

/-- `[A] ∈ S(A)` for every `A ≠ 0` (realized by `(0, -A) ∈ E_A(F)`). -/
theorem self_mem_selmerSubmodule (hK : ThreeIsogenyKummerMap) {ζ : F} (hz : ζ ^ 2 + ζ + 1 = 0)
    {A : F} (hA : A ≠ 0) :
    cubeClass (Units.mk0 A hA) ∈ selmerSubmodule hK hz A hA := by
  rw [mem_selmerSubmodule_iff]
  intro v
  have hAv : algebraMap F (v.adicCompletion F) A ≠ 0 := by simpa using hA
  simpa using self_mem_kummerImage hAv

/-- The global Kummer image lies in the genuine Selmer group `S(B)`. -/
theorem kummerHom_mem_selmer {K' : TotallyRealField} (E : MarkedCarrier K')
    [CharZero E.F] [NumberField E.F] (hK : ThreeIsogenyKummerMap)
    (hz : E.zeta ^ 2 + E.zeta + 1 = 0) (P : E.points) :
    kummerHom E hK hz P ∈ selmerSubmodule hK hz E.B E.B_ne_zero := by
  classical
  rw [kummerHom_apply, mem_selmerSubmodule_iff]
  intro v
  have hBv : algebraMap E.F (v.adicCompletion E.F) E.B ≠ 0 := by simpa using E.B_ne_zero
  change algebraMap E.F (v.adicCompletion E.F) (kummerRep E.B P) ∈ _
  cases P with
  | zero => simpa [kummerRep] using one_mem_kummerImage' _
  | some x y h =>
    change algebraMap E.F (v.adicCompletion E.F) (if y = 0 then E.B⁻¹ else y) ∈ _
    split_ifs with hy
    · refine ⟨1, one_ne_zero, Or.inr (Or.inl ?_)⟩
      rw [map_inv₀, inv_mul_cancel₀ hBv, one_pow]
    · have heq : y * (y + E.B) = x ^ 3 := (model_equation E.B x y).1 h.1
      refine ⟨1, one_ne_zero, Or.inr (Or.inr ⟨algebraMap E.F _ x, algebraMap E.F _ y,
        by simpa using hy, ?_, by ring⟩)⟩
      have := congrArg (algebraMap E.F (v.adicCompletion E.F)) heq
      simpa using this

theorem symbol_cube_left {ζ : F} {hs : CubicSymbolFamily F} (H : IsCubicHilbertSymbol F ζ hs)
    (v : Place F) (t b : (v.adicCompletion F)ˣ) : hs v (t ^ 3) b = 0 := by
  have h : t ^ 3 = t * (t * t) := pow_three t
  rw [h, H.bilinear_left, H.bilinear_left]
  have : (3 : ZMod 3) = 0 := rfl
  linear_combination (hs v t b) * this

theorem symbol_cube_right {ζ : F} {hs : CubicSymbolFamily F} (H : IsCubicHilbertSymbol F ζ hs)
    (v : Place F) (a t : (v.adicCompletion F)ˣ) : hs v a (t ^ 3) = 0 := by
  have h : t ^ 3 = t * (t * t) := pow_three t
  rw [h, H.bilinear_right, H.bilinear_right]
  have : (3 : ZMod 3) = 0 := rfl
  linear_combination (hs v a t) * this

theorem symbol_two_places {ζ : F} {hs : CubicSymbolFamily F} (H : IsCubicHilbertSymbol F ζ hs)
    (a b : Fˣ) {v₁ v₂ : Place F} (hne : v₁ ≠ v₂)
    (hoff : ∀ v, v ≠ v₁ → v ≠ v₂ → hs v (toCompletionUnit v a) (toCompletionUnit v b) = 0) :
    hs v₁ (toCompletionUnit v₁ a) (toCompletionUnit v₁ b) =
      -hs v₂ (toCompletionUnit v₂ a) (toCompletionUnit v₂ b) := by
  classical
  obtain ⟨-, hsum⟩ := H.reciprocity a b
  have hsupp : (Function.support fun v : Place F =>
      hs v (toCompletionUnit v a) (toCompletionUnit v b)) ⊆ (({v₁, v₂} : Finset (Place F)) :
        Set (Place F)) := by
    intro v hv
    by_contra hv'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hv'
    exact hv (hoff v hv'.1 hv'.2)
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair hne] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- `SelmerUpperBound` from `LocalLineSelmerSetup` with `dim S(ρ) ≤ 1` and `r₀ ≥ 1`. -/
theorem selmerUpperBound_of_comparison {K' : TotallyRealField} (E : MarkedCarrier K') [CharZero E.F]
    (hK : ThreeIsogenyKummerMap) (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    (L : LocalLineSelmerSetup (Fin 3) (CubeClass E.F))
    [FiniteDimensional F3 L.S] [FiniteDimensional F3 L.S']
    (hS : Module.finrank F3 L.S ≤ 1) (hr₀ : 1 ≤ Module.finrank F3 (LinearMap.range L.ev))
    (hRec : ∀ s : L.S, ∀ s' : L.S', Sec2_SelmerComparison.dotProduct (L.ev s) (L.nu s') = 0)
    (hsub : ∀ P, kummerHom E hK hz P ∈ L.S') :
    SelmerUpperBound E hK hz := by
  have h := L.selmer_comparison hRec
  simp only [Fintype.card_fin] at h
  refine ⟨L.S', inferInstance, ?_, hsub⟩
  change Module.finrank F3 L.S' ≤ 2
  omega

end SelmerAndReciprocity

/-! ## Section 3: Paper-faithful Step 1 on Proposition 2.2's `ρ` and `p_* ≡ 1 (mod 24)` -/

section Prop22Step1

/-- Cubic Euler criterion in `(ZMod p)ˣ` for `p - 1 = 3 * m`. -/
theorem units_cube_iff_mod {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : p - 1 = 3 * m) (a : (ZMod p)ˣ) :
    (∃ w : (ZMod p)ˣ, w ^ 3 = a) ↔ a ^ m = 1 := by
  have hcard : Nat.card (ZMod p)ˣ = 3 * m := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, hm]
  have hle : (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range ≤
      (powMonoidHom m : (ZMod p)ˣ →* (ZMod p)ˣ).ker := by
    rintro _ ⟨w, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply, ← pow_mul, ← hcard,
      pow_card_eq_one']
  have hm0 : 0 < m := by
    have := (Fact.out : p.Prime).two_le
    omega
  have heq : (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range =
      (powMonoidHom m : (ZMod p)ˣ →* (ZMod p)ˣ).ker := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [IsCyclic.card_powMonoidHom_range, IsCyclic.card_powMonoidHom_ker, hcard,
      Nat.gcd_mul_left_left, show Nat.gcd (3 * m) 3 = 3 from Nat.gcd_mul_right_left m 3,
      Nat.mul_div_cancel_left _ (by norm_num)]
  constructor
  · rintro ⟨w, rfl⟩
    exact hle ⟨w, rfl⟩
  · intro ha
    have : a ∈ (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range := heq ▸ ha
    exact this

/-- For every prime `p_* ≡ 1 (mod 3)` there exists a rational integer `t_*` coprime to `p_*`
that is a cubic nonresidue modulo `p_*` (with `t_*^{(p_*-1)/3} ≠ 1` in `𝔽_{p_*}`). -/
theorem exists_cubic_nonresidue {pStar : ℕ} (hp : pStar.Prime) (hmod : pStar % 3 = 1) :
    ∃ tStar : ℕ, Nat.Coprime tStar pStar ∧
      ((tStar : ZMod pStar) ^ ((pStar - 1) / 3) ≠ 1) := by
  have : Fact pStar.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod pStar)ˣ)
  have hord : orderOf g = pStar - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hm0 : 0 < (pStar - 1) / 3 := by
    have := hp.two_le; omega
  have hmlt : (pStar - 1) / 3 < orderOf g := by
    rw [hord]; have := hp.two_le; omega
  have hgn : g ^ ((pStar - 1) / 3) ≠ 1 := pow_ne_one_of_lt_orderOf hm0.ne' hmlt
  refine ⟨(g : ZMod pStar).val, ?_, ?_⟩
  · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have h0 : (((g : ZMod pStar).val : ℕ) : ZMod pStar) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [ZMod.natCast_zmod_val] at h0
    exact g.ne_zero h0
  · intro h
    rw [ZMod.natCast_zmod_val] at h
    exact hgn (Units.ext (by simpa using h))

private lemma det_eq_of_equiv_prod_smul {R Q A B : Type} [Field R]
    [AddCommGroup Q] [Module R Q]
    [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    (hfinQ : Module.Finite R Q) (hfinA : Module.Finite R A) (hfinB : Module.Finite R B)
    (e : Q ≃ₗ[R] A × B) (f : Module.End R Q) (c : R)
    (hA : ∀ x : Q, (e.toFun (f.toFun x)).1 = c • (e.toFun x).1)
    (hB : ∀ x : Q, (e.toFun (f.toFun x)).2 = (e.toFun x).2)
    (hcardR : 2 ≤ Nat.card R) (hcardA : Nat.card A = Nat.card R) :
    LinearMap.det f = c := by
  have : Module.Finite R Q := hfinQ
  have : Module.Finite R A := hfinA
  have : Module.Finite R B := hfinB
  have hrankA : Module.finrank R A = 1 := by
    have hpow := Module.natCard_eq_pow_finrank (K := R) (V := A)
    rw [hcardA] at hpow
    have h1 : Nat.card R ^ 1 = Nat.card R ^ Module.finrank R A := by simpa using hpow
    exact (Nat.pow_right_injective hcardR h1).symm
  have hconj : e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap =
      LinearMap.prodMap (c • (LinearMap.id : Module.End R A)) (LinearMap.id : Module.End R B) := by
    apply LinearMap.ext
    intro p
    obtain ⟨x, rfl⟩ := e.surjective p
    change e.toFun (f.toFun (e.invFun (e.toFun x))) = (c • (e.toFun x).1, (e.toFun x).2)
    rw [e.left_inv]
    exact Prod.ext (hA x) (hB x)
  rw [← LinearMap.det_conj f e, hconj, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
    LinearMap.det_smul, LinearMap.det_id, mul_one, hrankA, pow_one]

/-- In a Dedekind domain, for a nonzero element `C` and a maximal ideal `a` dividing `(C)`,
the 2-factor decomposition `Ideal.span {C} = a^e * J` with `a ⊔ J = ⊤` satisfies `a^e ⊔ J = ⊤`
and `Ideal.span {C} = a^e ⊓ J`, and for any `p ∣ C` with `v_a(p) = 1` we have `Ideal.span {p} = a * K_p`
with `a ⊔ K_p = ⊤` and `J ≤ K_p`. -/
theorem norm_modEq_of_crt_unramified {F : Type} [Field F] [NumberField F]
    {pStar : ℕ} (hp : pStar.Prime) (a : Place F) (ha : UnramifiedAbove a pStar)
    (hanorm : Ideal.absNorm a.asIdeal = pStar)
    {K_p : Ideal (𝓞 F)} (hcop : a.asIdeal ⊔ K_p = ⊤)
    (hprod : Ideal.span {(pStar : 𝓞 F)} = a.asIdeal * K_p)
    {u : 𝓞 F} {r : ℤ} (hu_a : u - (r : 𝓞 F) ∈ a.asIdeal) (hu_K : u - 1 ∈ K_p) :
    Algebra.norm ℤ u ≡ r [ZMOD pStar] := by
  classical
  have : Fact pStar.Prime := ⟨hp⟩
  let I : Ideal (𝓞 F) := Ideal.span {(pStar : 𝓞 F)}
  -- `ZMod pStar`-algebra structure on `𝓞 F ⧸ I`, `𝓞 F ⧸ a`, `𝓞 F ⧸ K_p`
  have hcharQ : ∀ x : 𝓞 F ⧸ I, (pStar : ℕ) • x = 0 := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk I), ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right x I (Ideal.mem_span_singleton_self _)
  have hcharA : ∀ x : 𝓞 F ⧸ a.asIdeal, (pStar : ℕ) • x = 0 := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk a.asIdeal), ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    have hpA : (pStar : 𝓞 F) ∈ a.asIdeal := by simpa [LiesAbove] using ha.1
    exact Ideal.mul_mem_right x a.asIdeal hpA
  have hcharK : ∀ x : 𝓞 F ⧸ K_p, (pStar : ℕ) • x = 0 := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk K_p), ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    have hpK : (pStar : 𝓞 F) ∈ K_p := by
      have hle : I ≤ K_p := by
        change Ideal.span {(pStar : 𝓞 F)} ≤ K_p
        rw [hprod]
        exact Ideal.mul_le_right
      exact hle (Ideal.mem_span_singleton_self _)
    exact Ideal.mul_mem_right x K_p hpK
  let : Module (ZMod pStar) (𝓞 F ⧸ I) := AddCommGroup.zmodModule hcharQ
  let : Module (ZMod pStar) (𝓞 F ⧸ a.asIdeal) := AddCommGroup.zmodModule hcharA
  let : Module (ZMod pStar) (𝓞 F ⧸ K_p) := AddCommGroup.zmodModule hcharK
  -- Build the `ZMod pStar`-linear equivalence `𝓞 F ⧸ I ≃ₗ[ZMod pStar] (ι → ZMod pStar)` via the `ℤ`-basis
  let b := RingOfIntegers.basis F
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let φ : 𝓞 F →+ (ι → ZMod pStar) :=
    { toFun := fun x i => ((b.repr x i : ℤ) : ZMod pStar)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hφ_ker : ∀ x : 𝓞 F, φ x = 0 ↔ x ∈ I := by
    intro x
    constructor
    · intro hx
      have hdvd : ∀ i : ι, (pStar : ℤ) ∣ b.repr x i := fun i => by
        have hi : ((b.repr x i : ℤ) : ZMod pStar) = 0 := congrFun hx i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
      choose c hc using hdvd
      have hsum : x = (pStar : 𝓞 F) * ∑ i : ι, (c i : ℤ) • b i := by
        calc x = ∑ i : ι, (b.repr x i) • b i := (b.sum_repr x).symm
          _ = ∑ i : ι, ((pStar : ℤ) * c i) • b i := by
              refine Finset.sum_congr rfl fun i _ => ?_; rw [hc i]
          _ = (pStar : ℤ) • ∑ i : ι, c i • b i := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => mul_smul _ _ _
          _ = (pStar : 𝓞 F) * ∑ i : ι, c i • b i := by
              rw [zsmul_eq_mul]; simp
      rw [hsum]
      exact Ideal.mul_mem_right _ I (Ideal.mem_span_singleton_self _)
    · intro hx
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
      ext i
      change ((b.repr x i : ℤ) : ZMod pStar) = 0
      have hxy : x = (pStar : ℤ) • y := by rw [hy, zsmul_eq_mul]; simp
      rw [hxy, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
      simp
  have hφ_surj : Function.Surjective φ := by
    intro v
    refine ⟨∑ i : ι, ((v i).val : ℤ) • b i, ?_⟩
    ext i
    change ((b.repr (∑ j : ι, ((v j).val : ℤ) • b j) i : ℤ) : ZMod pStar) = v i
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [map_zsmul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul,
        mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    · intro j _ hji
      rw [map_zsmul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_of_ne hji.symm, smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  let eAdd : (𝓞 F ⧸ I) ≃+ (ι → ZMod pStar) :=
    AddEquiv.ofBijective
      (QuotientAddGroup.lift I.toAddSubgroup φ (fun x hx => (hφ_ker x).mpr hx))
      ⟨(injective_iff_map_eq_zero _).mpr fun q hq => by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
          exact (QuotientAddGroup.eq_zero_iff x).mpr ((hφ_ker x).mp hq),
       fun v => by
          obtain ⟨x, rfl⟩ := hφ_surj v
          exact ⟨Ideal.Quotient.mk I x, rfl⟩⟩
  let eLin : (𝓞 F ⧸ I) ≃ₗ[ZMod pStar] (ι → ZMod pStar) :=
    { eAdd with
      map_smul' := fun c x => (eAdd.toAddMonoidHom.toZModLinearMap pStar).map_smul c x }
  have heLin_mk : ∀ x : 𝓞 F, eLin.toFun (Ideal.Quotient.mk I x) = φ x := fun _ => rfl
  -- Multiplication by `u` as a `ZMod pStar`-linear endomorphism of `𝓞 F ⧸ I`
  let mulQ : Module.End (ZMod pStar) (𝓞 F ⧸ I) :=
    (AddMonoidHom.mulLeft (Ideal.Quotient.mk I u)).toZModLinearMap pStar
  -- Step A: `LinearMap.det mulQ = (Algebra.norm ℤ u : ZMod pStar)`
  have hdet_norm : LinearMap.det mulQ = ((Algebra.norm ℤ u : ℤ) : ZMod pStar) := by
    let M : Matrix ι ι (ZMod pStar) :=
      (Algebra.leftMulMatrix b u).map (Int.castRingHom (ZMod pStar))
    have hconj : eLin.toLinearMap ∘ₗ mulQ ∘ₗ eLin.symm.toLinearMap = Matrix.toLin' M := by
      apply LinearMap.ext
      intro v
      obtain ⟨x, hx⟩ := hφ_surj v
      have hq : eLin.symm.toFun v = Ideal.Quotient.mk I x := by
        apply eLin.injective
        change eLin.toFun (eLin.invFun v) = eLin.toFun (Ideal.Quotient.mk I x)
        rw [eLin.right_inv v, heLin_mk, hx]
      change eLin.toFun (mulQ.toFun (eLin.symm.toFun v)) = M.mulVec v
      rw [hq]
      change eLin.toFun (Ideal.Quotient.mk I (u * x)) = M.mulVec v
      rw [heLin_mk]
      ext i
      change ((b.repr (u * x) i : ℤ) : ZMod pStar) = ∑ j : ι, M i j * v j
      have hrepr : b.repr (u * x) i = ∑ j : ι, Algebra.leftMulMatrix b u i j * b.repr x j := by
        have h := Algebra.leftMulMatrix_mulVec_repr b u x
        have hi := congrFun h i
        simpa [Matrix.mulVec, dotProduct] using hi.symm
      rw [hrepr, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul, ← hx]
      rfl
    rw [← LinearMap.det_conj mulQ eLin, hconj, LinearMap.det_toLin', Algebra.norm_eq_matrix_det b]
    exact (RingHom.map_det (Int.castRingHom (ZMod pStar)) (Algebra.leftMulMatrix b u)).symm
  -- Step B: 2-factor CRT `𝓞 F ⧸ I ≃ₗ[ZMod pStar] (𝓞 F ⧸ a.asIdeal) × (𝓞 F ⧸ K_p)`
  have hinf : a.asIdeal ⊓ K_p = I := by
    change a.asIdeal ⊓ K_p = Ideal.span {(pStar : 𝓞 F)}
    rw [hprod]
    exact (Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hcop)).symm
  let f : Bool → Ideal (𝓞 F) := fun c => match c with | true => a.asIdeal | false => K_p
  have hf_cop : Pairwise (Function.onFun IsCoprime f) := by
    rintro (_ | _) (_ | _) hne
    · exact absurd rfl hne
    · exact (Ideal.isCoprime_iff_sup_eq.mpr hcop).symm
    · exact Ideal.isCoprime_iff_sup_eq.mpr hcop
    · exact absurd rfl hne
  have hf_inf : ⨅ c : Bool, f c = I := by
    rw [iInf_bool_eq]
    exact hinf
  let ePi : 𝓞 F ⧸ (⨅ c : Bool, f c) ≃+* ((c : Bool) → 𝓞 F ⧸ f c) :=
    Ideal.quotientInfRingEquivPiQuotient f hf_cop
  let eProdRing : (𝓞 F ⧸ I) ≃+* (𝓞 F ⧸ a.asIdeal) × (𝓞 F ⧸ K_p) :=
    (Ideal.quotEquivOfEq hf_inf.symm).trans <|
      ePi.trans
        { toFun := fun g => (g true, g false)
          invFun := fun p c => match c with | true => p.1 | false => p.2
          left_inv := fun g => by funext c; cases c <;> rfl
          right_inv := fun p => by cases p; rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl }
  let eProd : (𝓞 F ⧸ I) ≃ₗ[ZMod pStar] (𝓞 F ⧸ a.asIdeal) × (𝓞 F ⧸ K_p) :=
    { eProdRing.toAddEquiv with
      map_smul' := fun c x =>
        (eProdRing.toAddEquiv.toAddMonoidHom.toZModLinearMap pStar).map_smul c x }
  have heProd_mk : ∀ x : 𝓞 F,
      eProd.toFun (Ideal.Quotient.mk I x) =
        (Ideal.Quotient.mk a.asIdeal x, Ideal.Quotient.mk K_p x) := fun _ => rfl
  -- Step C: finiteness, cardinality of `𝓞 F ⧸ a`, and coordinate actions of `mulQ`
  have hfinQ : Module.Finite (ZMod pStar) (𝓞 F ⧸ I) :=
    Module.Finite.of_surjective eLin.symm.toLinearMap eLin.symm.surjective
  have hfinA : Module.Finite (ZMod pStar) (𝓞 F ⧸ a.asIdeal) :=
    Module.Finite.of_surjective
      (((LinearMap.fst (ZMod pStar) (𝓞 F ⧸ a.asIdeal) (𝓞 F ⧸ K_p)).comp eProd.toLinearMap).comp
        eLin.symm.toLinearMap)
      ((Prod.fst_surjective.comp eProd.surjective).comp eLin.symm.surjective)
  have hfinK : Module.Finite (ZMod pStar) (𝓞 F ⧸ K_p) :=
    Module.Finite.of_surjective
      (((LinearMap.snd (ZMod pStar) (𝓞 F ⧸ a.asIdeal) (𝓞 F ⧸ K_p)).comp eProd.toLinearMap).comp
        eLin.symm.toLinearMap)
      ((Prod.snd_surjective.comp eProd.surjective).comp eLin.symm.surjective)
  have hcardR : 2 ≤ Nat.card (ZMod pStar) := by
    rw [Nat.card_zmod]
    exact hp.two_le
  have hcardA : Nat.card (𝓞 F ⧸ a.asIdeal) = Nat.card (ZMod pStar) := by
    have : Ideal.absNorm a.asIdeal = Nat.card (𝓞 F ⧸ a.asIdeal) := rfl
    rw [← this, hanorm, Nat.card_zmod]
  have hA : ∀ q : 𝓞 F ⧸ I,
      (eProd.toFun (mulQ.toFun q)).1 = (r : ZMod pStar) • (eProd.toFun q).1 := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    change (eProd.toFun (Ideal.Quotient.mk I (u * x))).1 =
      (r : ZMod pStar) • (eProd.toFun (Ideal.Quotient.mk I x)).1
    rw [heProd_mk, heProd_mk]
    dsimp only
    rw [map_mul]
    have hu_eq : Ideal.Quotient.mk a.asIdeal u = Ideal.Quotient.mk a.asIdeal (r : 𝓞 F) :=
      Ideal.Quotient.eq.mpr hu_a
    rw [hu_eq, ← map_mul, show (r : 𝓞 F) * x = r • x by rw [zsmul_eq_mul], map_zsmul]
    have h1 : (r : ZMod pStar) • Ideal.Quotient.mk a.asIdeal x =
        ((r : ℤ) • (1 : ZMod pStar)) • Ideal.Quotient.mk a.asIdeal x := by simp
    rw [h1, smul_assoc, one_smul]
  have hB : ∀ q : 𝓞 F ⧸ I, (eProd.toFun (mulQ.toFun q)).2 = (eProd.toFun q).2 := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    change (eProd.toFun (Ideal.Quotient.mk I (u * x))).2 =
      (eProd.toFun (Ideal.Quotient.mk I x)).2
    rw [heProd_mk, heProd_mk]
    dsimp only
    rw [map_mul]
    have hu_eq : Ideal.Quotient.mk K_p u = 1 := Ideal.Quotient.eq.mpr hu_K
    rw [hu_eq, one_mul]
  -- Step D: compute determinant via `det_eq_of_equiv_prod_smul`
  have hdet_eq : ((Algebra.norm ℤ u : ℤ) : ZMod pStar) = (r : ZMod pStar) := by
    rw [← hdet_norm]
    exact det_eq_of_equiv_prod_smul hfinQ hfinA hfinK eProd mulQ (r : ZMod pStar)
      hA hB hcardR hcardA
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hdet_eq

/-- **Proposition 2.2 datum** for `F = K(√s, ζ₃)`: a prime `p_* ≡ 1 (mod 24)`, an unramified
degree-1 place `a ∣ p_*` (e.g. from complete splitting of `p_*` in `T`), and an integer `ρ ∈ 𝓞 F`
with single-place mark `(1, 0, …, 0)` above `p_*`, unit at `6`, and `dim_{𝔽₃} S(ρ) ≤ 1`. -/
structure Prop22Datum (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (s : ℕ) [Fact (¬ IsSquare (s : K))] (hK : ThreeIsogenyKummerMap) where
  pStar : ℕ
  hp : pStar.Prime
  hmod24 : pStar % 24 = 1
  a : Place (FF K s)
  ha_unram : UnramifiedAbove a pStar
  ha_norm : Ideal.absNorm a.asIdeal = pStar
  ρ : 𝓞 (FF K s)
  hρ_ne : ρ ≠ 0
  hρ_mark_a : a.valuation (FF K s) (ρ : FF K s) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))
  hρ_mark_other : ∀ b : Place (FF K s), ((pStar : ℤ) : 𝓞 (FF K s)) ∈ b.asIdeal → b ≠ a →
    b.valuation (FF K s) (ρ : FF K s) = 1
  hρ_unit6 : ∀ v : Place (FF K s), ((6 : ℤ) : 𝓞 (FF K s)) ∈ v.asIdeal →
    v.valuation (FF K s) (ρ : FF K s) = 1
  hρ_selmer_fd : FiniteDimensional (ZMod 3)
    (selmerSubmodule hK (zeta_eq K s) (ρ : FF K s) (by exact_mod_cast hρ_ne))
  hρ_selmer_dim : Module.finrank (ZMod 3)
    (selmerSubmodule hK (zeta_eq K s) (ρ : FF K s) (by exact_mod_cast hρ_ne)) ≤ 1

/-- The corrected, paper-faithful output specification of Theorem 2.3, Step 1:
* `n₁ + l₁ = C³ ρ m₁` with `C = 54 p_* |N ρ|`;
* `(m₁), (n₁), (l₁)` are prime ideals of rational-prime norm, pairwise distinct, with `N(m₁) ≠ N(n₁)`;
* all three are coprime to `C` (hence units above `6`, `p_*`, and `ρ`);
* `m₁ n₁ l₁ ≡ u₀³ (mod C)` for a unit `u₀` mod `C` (so `m₁ n₁ l₁` is a local cube at every `v ∣ C`);
* `m₁ ≡ t_* (mod a)` for a cubic nonresidue `t_*` mod `p_*`, and `m₁ ≡ 1 (mod C)` at every `v ∣ C, v ≠ a`. -/
structure Prop22TerminalTripleSpec {F : Type} [Field F] [NumberField F]
    (pStar C tStar : ℕ) (a : Place F) (ρ m₁ n₁ l₁ : 𝓞 F) : Prop where
  linear : n₁ + l₁ = (C : 𝓞 F) ^ 3 * ρ * m₁
  prime_m : (Ideal.absNorm (Ideal.span {m₁})).Prime
  prime_n : (Ideal.absNorm (Ideal.span {n₁})).Prime
  prime_l : (Ideal.absNorm (Ideal.span {l₁})).Prime
  norm_ne_mn : Ideal.absNorm (Ideal.span {m₁}) ≠ Ideal.absNorm (Ideal.span {n₁})
  ne_mn : Ideal.span {m₁} ≠ Ideal.span {n₁}
  ne_ml : Ideal.span {m₁} ≠ Ideal.span {l₁}
  ne_nl : Ideal.span {n₁} ≠ Ideal.span {l₁}
  coprime_C_m : IsCoprime m₁ (C : 𝓞 F)
  coprime_C_n : IsCoprime n₁ (C : 𝓞 F)
  coprime_C_l : IsCoprime l₁ (C : 𝓞 F)
  tStar_coprime : Nat.Coprime tStar pStar
  tStar_noncube : (tStar : ZMod pStar) ^ ((pStar - 1) / 3) ≠ 1
  res_m_at_a : m₁ - (tStar : 𝓞 F) ∈ a.asIdeal
  res_m_off_a : ∀ v : Place F, ((C : ℤ) : 𝓞 F) ∈ v.asIdeal → v ≠ a →
    v.valuation F ((m₁ : F) - 1) ≤ v.valuation F (C : F)
  prod_cube_mod_C : ∃ u₀ : 𝓞 F, IsCoprime u₀ (C : 𝓞 F) ∧ (C : 𝓞 F) ∣ m₁ * n₁ * l₁ - u₀ ^ 3
  unit_above_pStar : ∀ b : Place F, ((pStar : ℤ) : 𝓞 F) ∈ b.asIdeal →
    m₁ ∉ b.asIdeal ∧ n₁ ∉ b.asIdeal ∧ l₁ ∉ b.asIdeal
  rho_unit : ρ ∉ Ideal.span {m₁} ∧ ρ ∉ Ideal.span {n₁} ∧ ρ ∉ Ideal.span {l₁}

/-- **Corrected Theorem 2.3, Step 1** over any totally complex number field `F`, using the
manuscript's exact 2-factor CRT residues at `a ∣ p_*` vs. `v ∣ C, v ≠ a` and ABHS Prop. 3.1. -/
theorem prop22TerminalTriple_of_abhs (habhs : ABHS_Proposition_3_1)
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    {pStar : ℕ} (hp : pStar.Prime) (hmod24 : pStar % 24 = 1)
    (a : Place F) (ha_unram : UnramifiedAbove a pStar) (ha_norm : Ideal.absNorm a.asIdeal = pStar)
    (ρ : 𝓞 F) (hρ : ρ ≠ 0) :
    let C := 54 * pStar * (Algebra.norm ℤ ρ).natAbs
    ∃ (tStar : ℕ) (m₁ n₁ l₁ : 𝓞 F), Prop22TerminalTripleSpec pStar C tStar a ρ m₁ n₁ l₁ := by
  classical
  intro C
  have hmod3 : pStar % 3 = 1 := by omega
  have hp_odd : pStar ≠ 2 := by rintro rfl; norm_num at hmod24
  obtain ⟨tStar, ht_cop, ht_nc⟩ := exists_cubic_nonresidue hp hmod3
  have hNpos : 0 < Algebra.norm ℤ ρ := norm_pos_of_isTotallyComplex hρ
  have hCpos : 0 < C := Nat.mul_pos (Nat.mul_pos (by norm_num) hp.pos) (Int.natAbs_pos.mpr hNpos.ne')
  have hC0 : (C : 𝓞 F) ≠ 0 := by exact_mod_cast hCpos.ne'
  have h2C : 2 ∣ C := ⟨27 * pStar * (Algebra.norm ℤ ρ).natAbs, by simp only [C]; ring⟩
  have hpC : pStar ∣ C := ⟨54 * (Algebra.norm ℤ ρ).natAbs, by simp only [C]; ring⟩
  have hNC : (Algebra.norm ℤ ρ).natAbs ∣ C := ⟨54 * pStar, by simp only [C]; ring⟩
  -- 2-factor CRT splitting of `(C)` and `(pStar)` at `a.asIdeal`
  have hIC_ne : (Ideal.span {(C : 𝓞 F)} : Ideal (𝓞 F)) ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hIp_ne : (Ideal.span {(pStar : 𝓞 F)} : Ideal (𝓞 F)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have haMax : a.asIdeal.IsMaximal := a.isMaximal
  obtain ⟨J, haJ, hC_fac⟩ := Ideal.eq_prime_pow_mul_coprime hIC_ne a.asIdeal
  obtain ⟨K_p, haKp, hp_fac⟩ := Ideal.eq_prime_pow_mul_coprime hIp_ne a.asIdeal
  set e := Multiset.count a.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(C : 𝓞 F)}))
  -- `e ≥ 1` because `pStar ∣ C` and `pStar ∈ a`
  have ha_dvd_C : a.asIdeal ∣ Ideal.span {(C : 𝓞 F)} := by
    rw [Ideal.dvd_span_singleton]
    obtain ⟨d, hd⟩ := hpC
    rw [hd]; push_cast
    exact Ideal.mul_mem_right _ _ (by simpa [LiesAbove] using ha_unram.1)
  have he_pos : 1 ≤ e := by
    have hmem : a.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(C : 𝓞 F)}) := by
      have h := (UniqueFactorizationMonoid.mem_normalizedFactors_iff hIC_ne).mpr
        ⟨a.prime, by simpa using ha_dvd_C⟩
      exact h
    exact Nat.succ_le_of_lt (Multiset.count_pos.mpr hmem)
  -- `count a (normalizedFactors (pStar)) = 1` because `UnramifiedAbove a pStar`
  have hp_count : Multiset.count a.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(pStar : 𝓞 F)})) = 1 := by
    have hval := ha_unram.2
    unfold ValEqAt at hval
    have hp0 : (pStar : 𝓞 F) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [show (pStar : F) = algebraMap (𝓞 F) F (pStar : 𝓞 F) by simp,
      HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity a hp0] at hval
    have hmult : multiplicity a.asIdeal (Ideal.span {(pStar : 𝓞 F)}) = 1 := by
      have := WithZero.coe_inj.mp hval
      have := congrArg Multiplicative.toAdd this
      simp at this
      omega
    have hfm : FiniteMultiplicity a.asIdeal (Ideal.span {(pStar : 𝓞 F)}) :=
      FiniteMultiplicity.of_prime_left a.prime hIp_ne
    have hem := hfm.emultiplicity_eq_multiplicity
    rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors a.irreducible hIp_ne,
      normalize_eq, hmult] at hem
    exact Nat.cast_injective hem
  rw [hp_count, pow_one] at hp_fac
  -- `J ≤ K_p` because `(C) ≤ (pStar)` and `a ⊔ J = ⊤`
  have hJ_le_Kp : J ≤ K_p := by
    have hCK : Ideal.span {(C : 𝓞 F)} ≤ Ideal.span {(pStar : 𝓞 F)} := by
      rw [Ideal.span_singleton_le_span_singleton]
      obtain ⟨d, hd⟩ := hpC
      exact ⟨(d : 𝓞 F), by rw [hd]; push_cast; ring⟩
    rw [hC_fac, hp_fac] at hCK
    have hK_dvd : K_p ∣ a.asIdeal ^ e * J := by
      rw [Ideal.dvd_iff_le]
      exact hCK.trans Ideal.mul_le_right
    have hcop_ae_Kp : IsCoprime (a.asIdeal ^ e) K_p :=
      (Ideal.isCoprime_iff_sup_eq.mpr haKp).pow_left
    have hJ_dvd : K_p ∣ J := by
      rw [Ideal.dvd_iff_le]
      intro z hz
      obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp hcop_ae_Kp
      have h1 : x * z ∈ K_p := Ideal.dvd_iff_le.mp hK_dvd (Ideal.mul_mem_mul hx hz)
      have h2 : y * z ∈ K_p := Ideal.mul_mem_right z K_p hy
      have : z = x * z + y * z := by linear_combination -z * hxy
      rw [this]; exact K_p.add_mem h1 h2
    exact Ideal.dvd_iff_le.mp hJ_dvd
  -- Extract `x ∈ a^e`, `y ∈ J` with `x + y = 1`
  have haeJ : a.asIdeal ^ e ⊔ J = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp (Ideal.isCoprime_iff_sup_eq.mpr haJ).pow_left
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp
    (haeJ.symm ▸ Submodule.mem_top : (1 : 𝓞 F) ∈ a.asIdeal ^ e ⊔ J)
  have hC_inf : Ideal.span {(C : 𝓞 F)} = a.asIdeal ^ e ⊓ J := by
    rw [hC_fac]
    exact Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr haeJ)
  have hdvdC_of_mem : ∀ z : 𝓞 F, z ∈ a.asIdeal ^ e → z ∈ J → (C : 𝓞 F) ∣ z := by
    intro z hza hzJ
    rw [← Ideal.mem_span_singleton, hC_inf]
    exact ⟨hza, hzJ⟩
  -- Define the 2-factor CRT residues `u_m, u_n, u_l, u₀`
  let um : 𝓞 F := (tStar : 𝓞 F) * y + 1 * x
  let un : 𝓞 F := -(tStar : 𝓞 F) * y + 1 * x
  let ul : 𝓞 F := (tStar : 𝓞 F) * y + (-1 : 𝓞 F) * x
  let u0 : 𝓞 F := -(tStar : 𝓞 F) * y + (-1 : 𝓞 F) * x
  have hcrt : ∀ r₁ r₂ : 𝓞 F, (r₁ * y + r₂ * x) - r₁ ∈ a.asIdeal ^ e ∧ (r₁ * y + r₂ * x) - r₂ ∈ J := by
    intro r₁ r₂
    refine ⟨?_, ?_⟩
    · have : (r₁ * y + r₂ * x) - r₁ = (r₂ - r₁) * x := by linear_combination r₁ * hxy
      rw [this]; exact Ideal.mul_mem_left _ _ hx
    · have : (r₁ * y + r₂ * x) - r₂ = (r₁ - r₂) * y := by linear_combination r₂ * hxy
      rw [this]; exact Ideal.mul_mem_left _ _ hy
  have hum := hcrt (tStar : 𝓞 F) 1
  have hun := hcrt (-(tStar : 𝓞 F)) 1
  have hul := hcrt (tStar : 𝓞 F) (-1)
  have hu0 := hcrt (-(tStar : 𝓞 F)) (-1)
  -- Helper: coprimality to `C` from coprimality to `a` and `J`
  have hisCop_C : ∀ u : 𝓞 F, u ∉ a.asIdeal → (∃ s : 𝓞 F, s * u - 1 ∈ J) → IsCoprime u (C : 𝓞 F) := by
    intro u hua ⟨s, hs⟩
    rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
    have hcop_a : Ideal.span {u} ⊔ a.asIdeal = ⊤ := by
      by_contra hne
      have heq := haMax.eq_of_le hne le_sup_right
      exact hua (heq ▸ (le_sup_left : Ideal.span {u} ≤ Ideal.span {u} ⊔ a.asIdeal)
        (Ideal.mem_span_singleton_self u))
    have hcop_ae : Ideal.span {u} ⊔ a.asIdeal ^ e = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp (Ideal.isCoprime_iff_sup_eq.mpr hcop_a).pow_right
    have hcop_J : Ideal.span {u} ⊔ J = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h1 : s * u ∈ Ideal.span {u} := Ideal.mul_mem_left _ s (Ideal.mem_span_singleton_self u)
      have : (1 : 𝓞 F) = s * u - (s * u - 1) := by ring
      rw [this]
      exact Submodule.sub_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right hs)
    rw [hC_fac]
    exact Ideal.isCoprime_iff_sup_eq.mp
      ((Ideal.isCoprime_iff_sup_eq.mpr hcop_ae).mul_right (Ideal.isCoprime_iff_sup_eq.mpr hcop_J))
  have ht_not_a : (tStar : 𝓞 F) ∉ a.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.mpr ht_cop).map (Int.castRingHom (𝓞 F))
    have h1 : (1 : 𝓞 F) ∈ a.asIdeal := by
      have hpA : (pStar : 𝓞 F) ∈ a.asIdeal := by simpa [LiesAbove] using ha_unram.1
      have : (1 : 𝓞 F) = u * (tStar : 𝓞 F) + v * (pStar : 𝓞 F) := by simpa using huv.symm
      rw [this]
      exact a.asIdeal.add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ hpA)
    exact haMax.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hae_le_a : a.asIdeal ^ e ≤ a.asIdeal := Ideal.pow_le_self (by omega)
  have hcop_um : IsCoprime um (C : 𝓞 F) := hisCop_C um
    (fun h => ht_not_a (by
      have := a.asIdeal.sub_mem h (hae_le_a hum.1)
      simpa [um] using this))
    ⟨1, by simpa [um] using hum.2⟩
  have hcop_un : IsCoprime un (C : 𝓞 F) := hisCop_C un
    (fun h => ht_not_a (by
      have h1 := a.asIdeal.sub_mem h (hae_le_a hun.1)
      simpa [un] using a.asIdeal.neg_mem h1))
    ⟨1, by simpa [un] using hun.2⟩
  have hcop_ul : IsCoprime ul (C : 𝓞 F) := hisCop_C ul
    (fun h => ht_not_a (by
      have := a.asIdeal.sub_mem h (hae_le_a hul.1)
      simpa [ul] using this))
    ⟨-1, by
      have : (-1 : 𝓞 F) * ul - 1 = -(ul - (-1)) := by ring
      rw [this]; exact J.neg_mem hul.2⟩
  have hcop_u0 : IsCoprime u0 (C : 𝓞 F) := hisCop_C u0
    (fun h => ht_not_a (by
      have h1 := a.asIdeal.sub_mem h (hae_le_a hu0.1)
      simpa [u0] using a.asIdeal.neg_mem h1))
    ⟨-1, by
      have : (-1 : 𝓞 F) * u0 - 1 = -(u0 - (-1)) := by ring
      rw [this]; exact J.neg_mem hu0.2⟩
  -- Apply ABHS Prop. 3.1 with `β = C³ ρ` and `(u₁, u₂, u₃) = (-un, um, ul)`
  set β : 𝓞 F := (C : 𝓞 F) ^ 3 * ρ with hβdef
  have hβ0 : β ≠ 0 := mul_ne_zero (pow_ne_zero 3 hC0) hρ
  have h2β : (2 : 𝓞 F) ∣ β := by
    obtain ⟨c, hc⟩ := h2C
    exact Dvd.dvd.mul_right (Dvd.dvd.pow ⟨(c : 𝓞 F), by rw [hc]; push_cast; ring⟩ (by norm_num)) _
  have hlin_u : (C : 𝓞 F) ∣ (-un) + β * um - ul := by
    have hdiff : (C : 𝓞 F) ∣ (-un) - ul := by
      apply hdvdC_of_mem
      · have : (-un) - ul = -(un - (-(tStar : 𝓞 F))) - (ul - (tStar : 𝓞 F)) := by ring
        rw [this]; exact (a.asIdeal ^ e).sub_mem ((a.asIdeal ^ e).neg_mem hun.1) hul.1
      · have : (-un) - ul = -(un - 1) - (ul - (-1)) := by ring
        rw [this]; exact J.sub_mem (J.neg_mem hun.2) hul.2
    have hβC : (C : 𝓞 F) ∣ β * um := ⟨(C : 𝓞 F) ^ 2 * ρ * um, by rw [hβdef]; ring⟩
    have : (-un) + β * um - ul = ((-un) - ul) + β * um := by ring
    rw [this]; exact dvd_add hdiff hβC
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hsum, c₁, c₂, c₃⟩ :=
    External.abhs_unit_ideal habhs F C β (-un) um ul hCpos hβ0 h2β hcop_un.neg_left hcop_um hcop_ul hlin_u
  -- Set `(m₁, n₁, l₁) = (p₂, -p₁, p₃)`
  refine ⟨tStar, p₂, -p₁, p₃, ?_⟩
  have hspan_neg : Ideal.span {-p₁} = Ideal.span {p₁} := Ideal.span_singleton_neg p₁
  have hcm : (C : 𝓞 F) ∣ p₂ - um := c₂
  have hcn : (C : 𝓞 F) ∣ -p₁ - un := by
    have : -p₁ - un = -(p₁ - (-un)) := by ring
    rw [this]; exact c₁.neg_right
  have hcl : (C : 𝓞 F) ∣ p₃ - ul := c₃
  have hlin : -p₁ + p₃ = (C : 𝓞 F) ^ 3 * ρ * p₂ := by rw [← hsum, hβdef]; ring
  have hpm := hp₂
  have hpn : (Ideal.absNorm (Ideal.span {-p₁})).Prime := by rwa [hspan_neg]
  have hpl := hp₃
  have hMm := span_isMaximal_of_prime_norm hpm
  have hMn := span_isMaximal_of_prime_norm hpn
  have hMl := span_isMaximal_of_prime_norm hpl
  -- Coprimality of `m₁, n₁, l₁` to `C`
  have hcop_of_dvd : ∀ {z u : 𝓞 F}, (C : 𝓞 F) ∣ z - u → IsCoprime u (C : 𝓞 F) →
      IsCoprime z (C : 𝓞 F) := by
    rintro z u ⟨q, hq⟩ ⟨s, t, hst⟩
    refine ⟨s, t - s * q, ?_⟩
    linear_combination hst + s * hq
  have hcop_m : IsCoprime p₂ (C : 𝓞 F) := hcop_of_dvd hcm hcop_um
  have hcop_n : IsCoprime (-p₁) (C : 𝓞 F) := hcop_of_dvd hcn hcop_un
  have hcop_l : IsCoprime p₃ (C : 𝓞 F) := hcop_of_dvd hcl hcop_ul
  -- `N(m₁) ≡ tStar (mod pStar)` and `N(n₁) ≡ -tStar (mod pStar)`, so `N(m₁) ≠ N(n₁)`
  have hNm : Algebra.norm ℤ p₂ ≡ (tStar : ℤ) [ZMOD pStar] := by
    have h1 : Algebra.norm ℤ p₂ ≡ Algebra.norm ℤ um [ZMOD pStar] :=
      (norm_modEq_of_dvd_sub C hcm).of_dvd (by exact_mod_cast hpC)
    have h2 : Algebra.norm ℤ um ≡ (tStar : ℤ) [ZMOD pStar] :=
      norm_modEq_of_crt_unramified hp a ha_unram ha_norm haKp hp_fac
        (by simpa [um] using hae_le_a hum.1) (hJ_le_Kp hum.2)
    exact h1.trans h2
  have hNn : Algebra.norm ℤ (-p₁) ≡ -(tStar : ℤ) [ZMOD pStar] := by
    have h1 : Algebra.norm ℤ (-p₁) ≡ Algebra.norm ℤ un [ZMOD pStar] :=
      (norm_modEq_of_dvd_sub C hcn).of_dvd (by exact_mod_cast hpC)
    have h2 : Algebra.norm ℤ un ≡ -(tStar : ℤ) [ZMOD pStar] :=
      norm_modEq_of_crt_unramified hp a ha_unram ha_norm haKp hp_fac
        (by simpa [un] using hae_le_a hun.1) (hJ_le_Kp hun.2)
    exact h1.trans h2
  have hne0 : ∀ z : 𝓞 F, (Ideal.absNorm (Ideal.span {z})).Prime → z ≠ 0 := by
    rintro z hz rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.absNorm_bot] at hz
    exact Nat.not_prime_zero hz
  have hposm : 0 < Algebra.norm ℤ p₂ := norm_pos_of_isTotallyComplex (hne0 _ hpm)
  have hposn : 0 < Algebra.norm ℤ (-p₁) := norm_pos_of_isTotallyComplex (hne0 _ hpn)
  have hpt : ¬ ((pStar : ℤ) ∣ (tStar : ℤ)) := by
    intro h
    have : pStar ∣ tStar := by exact_mod_cast h
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp ht_cop.symm this
  have hnorm_ne : Ideal.absNorm (Ideal.span {p₂}) ≠ Ideal.absNorm (Ideal.span {-p₁}) := by
    intro heq
    rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton] at heq
    apply norms_distinct_of_residue_neq hp hp_odd hpt hNm hNn
    omega
  have hmn : Ideal.span {p₂} ≠ Ideal.span {-p₁} := fun h => hnorm_ne (congrArg Ideal.absNorm h)
  -- `C` avoids `(m₁), (n₁), (l₁)`
  have hC_not_mem : ∀ {z : 𝓞 F}, (Ideal.span {z}).IsMaximal → IsCoprime z (C : 𝓞 F) →
      (C : 𝓞 F) ∉ Ideal.span {z} := by
    intro z hM ⟨s, t, hst⟩ hCmem
    apply hM.ne_top
    rw [Ideal.eq_top_iff_one, ← hst]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ s (Ideal.mem_span_singleton_self z))
      (Ideal.mul_mem_left _ t hCmem)
  have hCm : (C : 𝓞 F) ∉ Ideal.span {p₂} := hC_not_mem hMm hcop_m
  have hCn : (C : 𝓞 F) ∉ Ideal.span {-p₁} := hC_not_mem hMn hcop_n
  have hCl : (C : 𝓞 F) ∉ Ideal.span {p₃} := hC_not_mem hMl hcop_l
  have hρC : ∀ P : Ideal (𝓞 F), ρ ∈ P → (C : 𝓞 F) ∈ P := by
    intro P hP
    have h1 : ((Ideal.absNorm (Ideal.span {ρ}) : ℕ) : 𝓞 F) ∈ P :=
      (Ideal.span_singleton_le_iff_mem _).2 hP (Ideal.absNorm_mem _)
    rw [Ideal.absNorm_span_singleton] at h1
    obtain ⟨c, hc⟩ := hNC
    rw [hc]; push_cast; exact P.mul_mem_right _ h1
  -- Product `m₁ * n₁ * l₁ ≡ u₀³ (mod C)`
  have hprod_cube : (C : 𝓞 F) ∣ p₂ * (-p₁) * p₃ - u0 ^ 3 := by
    have h1 : (C : 𝓞 F) ∣ um * un * ul - u0 ^ 3 := by
      apply hdvdC_of_mem
      · have hmul : um * un * ul - u0 ^ 3 =
            (um - (tStar : 𝓞 F)) * (un * ul) +
            (tStar : 𝓞 F) * (un - (-(tStar : 𝓞 F))) * ul +
            (tStar : 𝓞 F) * (-(tStar : 𝓞 F)) * (ul - (tStar : 𝓞 F)) -
            (u0 - (-(tStar : 𝓞 F))) * (u0 ^ 2 + u0 * (-(tStar : 𝓞 F)) + (-(tStar : 𝓞 F)) ^ 2) := by
          ring
        rw [hmul]
        exact (a.asIdeal ^ e).sub_mem
          ((a.asIdeal ^ e).add_mem
            ((a.asIdeal ^ e).add_mem (Ideal.mul_mem_right _ _ hum.1)
              (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hun.1)))
            (Ideal.mul_mem_left _ _ hul.1))
          (Ideal.mul_mem_right _ _ hu0.1)
      · have hmul : um * un * ul - u0 ^ 3 =
            (um - 1) * (un * ul) + 1 * (un - 1) * ul + 1 * 1 * (ul - (-1)) -
            (u0 - (-1)) * (u0 ^ 2 + u0 * (-1) + (-1) ^ 2) := by ring
        rw [hmul]
        exact J.sub_mem
          (J.add_mem
            (J.add_mem (Ideal.mul_mem_right _ _ hum.2)
              (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hun.2)))
            (Ideal.mul_mem_left _ _ hul.2))
          (Ideal.mul_mem_right _ _ hu0.2)
    have h2 : (C : 𝓞 F) ∣ p₂ * (-p₁) * p₃ - um * un * ul := by
      have : p₂ * (-p₁) * p₃ - um * un * ul =
          (p₂ - um) * ((-p₁) * p₃) + um * ((-p₁) - un) * p₃ + um * un * (p₃ - ul) := by ring
      rw [this]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left hcm _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hcn _) _))
        (dvd_mul_of_dvd_right hcl _)
    have : p₂ * (-p₁) * p₃ - u0 ^ 3 = (p₂ * (-p₁) * p₃ - um * un * ul) + (um * un * ul - u0 ^ 3) := by
      ring
    rw [this]; exact dvd_add h2 h1
  -- Residue of `m₁` at `a` and off `a`
  have hres_m_a : p₂ - (tStar : 𝓞 F) ∈ a.asIdeal := by
    have hcm_mem : p₂ - um ∈ a.asIdeal := by
      have : p₂ - um ∈ Ideal.span {(C : 𝓞 F)} := Ideal.mem_span_singleton.mpr hcm
      rw [hC_inf] at this
      exact hae_le_a this.1
    have : p₂ - (tStar : 𝓞 F) = (p₂ - um) + (um - (tStar : 𝓞 F)) := by ring
    rw [this]; exact a.asIdeal.add_mem hcm_mem (hae_le_a hum.1)
  have hres_m_off : ∀ v : Place F, ((C : ℤ) : 𝓞 F) ∈ v.asIdeal → v ≠ a →
      v.valuation F ((p₂ : F) - 1) ≤ v.valuation F (C : F) := by
    intro v hvC hva
    -- Every `v ∣ C, v ≠ a` has `v.intValuation z ≤ v.intValuation C` for `z ∈ J`
    have hJ_val : ∀ z ∈ J, v.intValuation z ≤ v.intValuation (C : 𝓞 F) := by
      intro z hz
      have hcount : Multiset.count v.asIdeal
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(C : 𝓞 F)})) ≤
          Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors J) := by
        -- From `(C) = a^e * J` and `v ≠ a`
        have hJ_ne : J ≠ ⊥ := by
          intro hJ0; rw [hJ0, Ideal.mul_bot] at hC_fac; exact hIC_ne hC_fac
        have hae_ne : a.asIdeal ^ e ≠ ⊥ := pow_ne_zero e a.ne_bot
        have hfac := UniqueFactorizationMonoid.normalizedFactors_mul hae_ne hJ_ne
        rw [← hC_fac] at hfac
        have hc := congrArg (Multiset.count v.asIdeal) hfac
        rw [Multiset.count_add] at hc
        have hzero : Multiset.count v.asIdeal
            (UniqueFactorizationMonoid.normalizedFactors (a.asIdeal ^ e)) = 0 := by
          rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
            UniqueFactorizationMonoid.normalizedFactors_irreducible a.irreducible,
            Multiset.count_singleton]
          have hne : v.asIdeal ≠ a.asIdeal := fun h => hva (HeightOneSpectrum.ext h)
          simp [normalize_eq, hne]
        rw [hzero, zero_add] at hc
        omega
      set n := Multiset.count v.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(C : 𝓞 F)}))
      have hC_eq : v.intValuation (C : 𝓞 F) = WithZero.exp (-(n : ℤ)) := by
        rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v hC0]
        have hfm : FiniteMultiplicity v.asIdeal (Ideal.span {(C : 𝓞 F)}) :=
          FiniteMultiplicity.of_prime_left v.prime hIC_ne
        have hem := hfm.emultiplicity_eq_multiplicity
        rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hIC_ne,
          normalize_eq] at hem
        have hn : multiplicity v.asIdeal (Ideal.span {(C : 𝓞 F)}) = n := Nat.cast_injective hem.symm
        rw [hn]
      rw [hC_eq, HeightOneSpectrum.intValuation_le_pow_iff_mem]
      have hJ_le_vn : J ≤ v.asIdeal ^ n := by
        rw [← Ideal.dvd_iff_le]
        have hJ_ne : J ≠ ⊥ := by
          intro hJ0; rw [hJ0, Ideal.mul_bot] at hC_fac; exact hIC_ne hC_fac
        rw [← Ideal.prod_normalizedFactors_eq_self hJ_ne]
        have hsub : Multiset.replicate n v.asIdeal ≤
            UniqueFactorizationMonoid.normalizedFactors J :=
          Multiset.le_iff_count.mpr fun q => by
            by_cases hqv : q = v.asIdeal
            · subst hqv; simpa using hcount
            · simp [Multiset.count_replicate, Ne.symm hqv]
        simpa [Multiset.prod_replicate] using Multiset.prod_dvd_prod_of_le hsub
      exact hJ_le_vn hz
    have h1 : v.intValuation (p₂ - um) ≤ v.intValuation (C : 𝓞 F) := by
      obtain ⟨q, hq⟩ := hcm
      rw [hq, map_mul]
      calc v.intValuation (C : 𝓞 F) * v.intValuation q
          ≤ v.intValuation (C : 𝓞 F) * 1 := mul_le_mul_of_nonneg_left (v.intValuation_le_one q) zero_le
        _ = v.intValuation (C : 𝓞 F) := mul_one _
    have h2 : v.intValuation (um - 1) ≤ v.intValuation (C : 𝓞 F) := hJ_val _ hum.2
    have hsum_val : v.intValuation (p₂ - 1) ≤ v.intValuation (C : 𝓞 F) := by
      have : p₂ - 1 = (p₂ - um) + (um - 1) := by ring
      rw [this]
      exact (Valuation.map_add _ _ _).trans (max_le h1 h2)
    have hL : v.valuation F ((p₂ : F) - 1) = v.intValuation (p₂ - 1) := by
      rw [show ((p₂ : F) - 1) = algebraMap (𝓞 F) F (p₂ - 1) by simp,
        HeightOneSpectrum.valuation_of_algebraMap]
    have hR : v.valuation F (C : F) = v.intValuation (C : 𝓞 F) := by
      rw [show (C : F) = algebraMap (𝓞 F) F (C : 𝓞 F) by simp,
        HeightOneSpectrum.valuation_of_algebraMap]
    rw [hL, hR]
    exact hsum_val
  refine ⟨hlin, hpm, hpn, hpl, hnorm_ne, hmn, ?_, ?_, hcop_m, hcop_n, hcop_l, ht_cop, ht_nc,
    hres_m_a, hres_m_off, ⟨u0, hcop_u0, hprod_cube⟩, ?_,
    ⟨fun h => hCm (hρC _ h), fun h => hCn (hρC _ h), fun h => hCl (hρC _ h)⟩⟩
  · -- `(m₁) ≠ (l₁)`
    intro h
    apply hmn
    have hl : p₃ ∈ Ideal.span {p₂} := h ▸ Ideal.mem_span_singleton_self _
    have hn : -p₁ ∈ Ideal.span {p₂} := by
      have : -p₁ = (C : 𝓞 F) ^ 3 * ρ * p₂ - p₃ := by linear_combination hlin
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)) hl
    exact (hMn.eq_of_le hMm.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hn)).symm
  · -- `(n₁) ≠ (l₁)`
    intro h
    have hl : p₃ ∈ Ideal.span {-p₁} := h ▸ Ideal.mem_span_singleton_self _
    have hprod : (C : 𝓞 F) ^ 3 * ρ * p₂ ∈ Ideal.span {-p₁} := by
      rw [← hlin]; exact Ideal.add_mem _ (Ideal.mem_span_singleton_self _) hl
    rcases hMn.isPrime.mem_or_mem hprod with h1 | h1
    · rcases hMn.isPrime.mem_or_mem h1 with h2 | h2
      · exact hCn (hMn.isPrime.mem_of_pow_mem _ h2)
      · exact hCn (hρC _ h2)
    · exact hmn (hMm.eq_of_le hMn.ne_top ((Ideal.span_singleton_le_iff_mem _).2 h1))
  · -- units above `p_*`
    intro b hb
    have hCb : (C : 𝓞 F) ∈ b.asIdeal := by
      obtain ⟨c, hc⟩ := hpC
      rw [hc]; push_cast
      exact b.asIdeal.mul_mem_right _ (by simpa using hb)
    have hnot : ∀ {z : 𝓞 F}, IsCoprime z (C : 𝓞 F) → z ∉ b.asIdeal := by
      intro z ⟨s, t, hst⟩ hz
      apply b.isPrime.ne_top
      rw [Ideal.eq_top_iff_one, ← hst]
      exact b.asIdeal.add_mem (Ideal.mul_mem_left _ s hz) (Ideal.mul_mem_left _ t hCb)
    exact ⟨hnot hcop_m, hnot hcop_n, hnot hcop_l⟩

/-- **Local Kummer equality at all `v ∣ C`**: on the corrected Step 1 triple, `m₁ * n₁ * l₁` is a
local cube in `v.adicCompletion F` at every place `v ∣ C` (including `a ∣ p_*` and every `v ∣ 3`),
so `KummerImage (B_v) = KummerImage (ρ_v)`. -/
theorem kummerImage_B_eq_rho_at_C {F : Type} [Field F] [NumberField F]
    {pStar C tStar : ℕ} {a : Place F} {ρ m₁ n₁ l₁ : 𝓞 F} (h27 : 27 ∣ C)
    (hT : Prop22TerminalTripleSpec pStar C tStar a ρ m₁ n₁ l₁)
    (v : Place F) (hvC : ((C : ℤ) : 𝓞 F) ∈ v.asIdeal) :
    KummerImage (algebraMap F (v.adicCompletion F) ((ρ * m₁ * n₁ * l₁ : 𝓞 F) : F)) =
      KummerImage (algebraMap F (v.adicCompletion F) (ρ : F)) := by
  obtain ⟨u₀, hcop, hdvd⟩ := hT.prod_cube_mod_C
  have hu₀ : u₀ ∉ v.asIdeal := by
    intro hu
    obtain ⟨s, t, hst⟩ := hcop
    apply v.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hst]
    exact v.asIdeal.add_mem (Ideal.mul_mem_left _ s hu) (Ideal.mul_mem_left _ t (by simpa using hvC))
  obtain ⟨w, hw⟩ := isCube_in_completion_of_dvd_sub_cube h27 v hvC hu₀ hdvd
  have hne0 : ∀ z : 𝓞 F, (Ideal.absNorm (Ideal.span {z})).Prime → z ≠ 0 := by
    rintro z hz rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.absNorm_bot] at hz
    exact Nat.not_prime_zero hz
  have hmnl0 : ((m₁ * n₁ * l₁ : 𝓞 F) : F) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (hne0 _ hT.prime_m) (hne0 _ hT.prime_n)) (hne0 _ hT.prime_l)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hw
    have : algebraMap F (v.adicCompletion F) ((m₁ * n₁ * l₁ : 𝓞 F) : F) = 0 := hw.symm
    exact hmnl0 ((algebraMap F (v.adicCompletion F)).injective (by simpa using this))
  have hB_eq : algebraMap F (v.adicCompletion F) ((ρ * m₁ * n₁ * l₁ : 𝓞 F) : F) =
      algebraMap F (v.adicCompletion F) (ρ : F) * w ^ 3 := by
    rw [hw, ← map_mul]
    congr 1
    push_cast; ring
  rw [hB_eq]
  exact kummerImage_mul_cube hw0

/-- **Automatic `r₀ ≥ 1` (`ev_{(m₁)}([ρ]) ≠ 0`) via two-place cubic Hilbert reciprocity!**
Using `IsCubicHilbertSymbol` (imported in `ExternalInputs.classical.cubicReciprocity`), Newton–Hensel
at `v ∣ C, v ≠ a`, and `tame` at `a` and all `v ∤ C`, we prove `hs (placeOf m₁) m₁ ρ ≠ 0`, and
therefore **`ρ` is NOT a local cube in `(placeOf m₁).adicCompletion F`**! -/
theorem not_localCube_rho_at_m1 {F : Type} [Field F] [NumberField F]
    {ζ : F} (hz : ζ ^ 2 + ζ + 1 = 0) {hs : CubicSymbolFamily F}
    (H : IsCubicHilbertSymbol F ζ hs)
    {pStar tStar : ℕ} (hp : pStar.Prime) (hmod24 : pStar % 24 = 1)
    (a : Place F) (ha_unram : UnramifiedAbove a pStar) (ha_norm : Ideal.absNorm a.asIdeal = pStar)
    {ρ m₁ n₁ l₁ : 𝓞 F} (hρ : ρ ≠ 0)
    (hρ_a : a.valuation F (ρ : F) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)))
    (hT : Prop22TerminalTripleSpec pStar (54 * pStar * (Algebra.norm ℤ ρ).natAbs) tStar a ρ m₁ n₁ l₁) :
    ¬ ∃ t : (placeOf m₁ hT.prime_m).adicCompletion F,
        algebraMap F ((placeOf m₁ hT.prime_m).adicCompletion F) (ρ : F) = t ^ 3 := by
  classical
  set C := 54 * pStar * (Algebra.norm ℤ ρ).natAbs
  have h27C : 27 ∣ C := ⟨2 * pStar * (Algebra.norm ℤ ρ).natAbs, by simp only [C]; ring⟩
  have h3C : 3 ∣ C := ⟨18 * pStar * (Algebra.norm ℤ ρ).natAbs, by simp only [C]; ring⟩
  have hpC : pStar ∣ C := ⟨54 * (Algebra.norm ℤ ρ).natAbs, by simp only [C]; ring⟩
  have hNC : (Algebra.norm ℤ ρ).natAbs ∣ C := ⟨54 * pStar, by simp only [C]; ring⟩
  have hm0 : m₁ ≠ 0 := by
    rintro rfl
    have := hT.prime_m
    rw [Ideal.span_singleton_eq_bot.mpr rfl, Ideal.absNorm_bot] at this
    exact Nat.not_prime_zero this
  have hρF : (ρ : F) ≠ 0 := by exact_mod_cast hρ
  have hmF : (m₁ : F) ≠ 0 := by exact_mod_cast hm0
  let uρ : Fˣ := Units.mk0 (ρ : F) hρF
  let um : Fˣ := Units.mk0 (m₁ : F) hmF
  set wm : Place F := placeOf m₁ hT.prime_m
  -- `ζ` as an algebraic integer in `𝓞 F`
  have hζ_int : IsIntegral ℤ ζ := by
    refine ⟨X ^ 2 + X + 1, by monicity!, ?_⟩
    simpa using hz
  let ζO : 𝓞 F := ⟨ζ, hζ_int⟩
  have hζO_eq : ζO ^ 2 + ζO + 1 = 0 := by
    apply Subtype.ext
    change ζ ^ 2 + ζ + 1 = 0
    exact hz
  have hζO_coe : (ζO : F) = ζ := rfl
  -- Cube root factoring in any field: if `z^2 + z + 1 = 0` and `y^3 = 1`, then `y ∈ {1, z, z^2}`
  have hcube_cases : ∀ {k : Type} [Field k] {z y : k}, z ^ 2 + z + 1 = 0 → y ^ 3 = 1 →
      y = 1 ∨ y = z ∨ y = z ^ 2 := by
    intro k _ z y hz' hy'
    have hfac : (y - 1) * (y - z) * (y - z ^ 2) = 0 := by
      linear_combination hy' + (-y ^ 2 + y * z - z + 1) * hz'
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  -- Helper: for any place `v ∤ 3` with `m₁ ∉ v`, `∃ k : ZMod 3` with `m₁^((Nv-1)/3) ≡ ζ^k (mod v)`
  have htame_exp : ∀ (v : Place F), v.valuation F (3 : F) = 1 → m₁ ∉ v.asIdeal →
      ∃ k : ZMod 3,
        Valued.v ((toCompletionUnit v um : (v.adicCompletion F)ˣ) ^ ((Ideal.absNorm v.asIdeal - 1) / 3) -
          (algebraMap F (v.adicCompletion F) ζ) ^ k.val) < 1 := by
    intro v hv3 hmv
    have _ : v.asIdeal.IsMaximal := v.isMaximal
    let kv := 𝓞 F ⧸ v.asIdeal
    let _ : Field kv := Ideal.Quotient.field v.asIdeal
    let _ : Fintype kv := Fintype.ofFinite kv
    let q := Ideal.absNorm v.asIdeal
    have hqcard : Fintype.card kv = q := by
      rw [← Nat.card_eq_fintype_card]; rfl
    let mk := Ideal.Quotient.mk v.asIdeal
    have hζk : mk ζO ^ 2 + mk ζO + 1 = 0 := by
      have := congrArg mk hζO_eq; simpa using this
    have hζk_ne1 : mk ζO ≠ 1 := by
      intro h1
      rw [h1, one_pow] at hζk
      have h30 : mk (3 : 𝓞 F) = 0 := by
        have h3eq : mk (3 : 𝓞 F) = (1 : kv) + 1 + 1 := by
          rw [show (3 : 𝓞 F) = 1 + 1 + 1 by norm_num, map_add, map_add, map_one]
        rw [h3eq]
        exact hζk
      have h3mem : (3 : 𝓞 F) ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h30
      have h3lt : v.valuation F (3 : F) < 1 := by
        rw [show (3 : F) = algebraMap (𝓞 F) F 3 by rw [map_ofNat],
          HeightOneSpectrum.valuation_lt_one_iff_mem]
        exact h3mem
      rw [hv3] at h3lt; exact lt_irrefl 1 h3lt
    have hζk_ne0 : mk ζO ≠ 0 := by
      rintro h0; rw [h0] at hζk; simp at hζk
    let ζu : kvˣ := Units.mk0 (mk ζO) hζk_ne0
    have hord3 : orderOf ζu = 3 := by
      apply orderOf_eq_prime
      · apply Units.ext; change mk ζO ^ 3 = 1
        linear_combination (mk ζO - 1) * hζk
      · intro h1; exact hζk_ne1 (congrArg Units.val h1)
    have h3dvd : 3 ∣ q - 1 := by
      have hdvd := orderOf_dvd_card (x := ζu)
      rw [hord3, Fintype.card_units, hqcard] at hdvd
      exact hdvd
    have hmne : mk m₁ ≠ 0 := fun h0 => hmv (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    let mu : kvˣ := Units.mk0 (mk m₁) hmne
    have hmu_pow : (mk m₁ ^ ((q - 1) / 3)) ^ 3 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel h3dvd]
      have hcard : Fintype.card kvˣ = q - 1 := by rw [Fintype.card_units, hqcard]
      have := pow_card_eq_one (x := mu)
      rw [hcard] at this
      exact congrArg Units.val this
    rcases hcube_cases (k := kv) hζk hmu_pow with h0 | h1 | h2
    · refine ⟨0, ?_⟩
      have hmem : m₁ ^ ((q - 1) / 3) - ζO ^ (0 : ZMod 3).val ∈ v.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_pow]
        simpa [ZMod.val_zero] using sub_eq_zero.mpr h0
      have hlt : v.valuation F ((m₁ : F) ^ ((q - 1) / 3) - ζ ^ (0 : ZMod 3).val) < 1 := by
        rw [show (m₁ : F) ^ ((q - 1) / 3) - ζ ^ (0 : ZMod 3).val =
            algebraMap (𝓞 F) F (m₁ ^ ((q - 1) / 3) - ζO ^ (0 : ZMod 3).val) by simp,
          HeightOneSpectrum.valuation_lt_one_iff_mem]
        exact hmem
      have hlt' : Valued.v (algebraMap F (v.adicCompletion F) ((m₁ : F) ^ ((q - 1) / 3) - ζ ^ (0 : ZMod 3).val)) < 1 := by
        rwa [valued_algebraMap]
      simpa [toCompletionUnit, um, q, map_sub, map_pow] using hlt'
    · refine ⟨1, ?_⟩
      have hmem : m₁ ^ ((q - 1) / 3) - ζO ^ (1 : ZMod 3).val ∈ v.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_pow]
        simpa [ZMod.val_one] using sub_eq_zero.mpr h1
      have hlt : v.valuation F ((m₁ : F) ^ ((q - 1) / 3) - ζ ^ (1 : ZMod 3).val) < 1 := by
        rw [show (m₁ : F) ^ ((q - 1) / 3) - ζ ^ (1 : ZMod 3).val =
            algebraMap (𝓞 F) F (m₁ ^ ((q - 1) / 3) - ζO ^ (1 : ZMod 3).val) by
              simp [hζO_coe],
          HeightOneSpectrum.valuation_lt_one_iff_mem]
        exact hmem
      have hlt' : Valued.v (algebraMap F (v.adicCompletion F) ((m₁ : F) ^ ((q - 1) / 3) - ζ ^ (1 : ZMod 3).val)) < 1 := by
        rwa [valued_algebraMap]
      simpa [toCompletionUnit, um, q, map_sub, map_pow] using hlt'
    · refine ⟨2, ?_⟩
      have hmem : m₁ ^ ((q - 1) / 3) - ζO ^ (2 : ZMod 3).val ∈ v.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_pow]
        simpa [show (2 : ZMod 3).val = 2 from rfl] using sub_eq_zero.mpr h2
      have hlt : v.valuation F ((m₁ : F) ^ ((q - 1) / 3) - ζ ^ (2 : ZMod 3).val) < 1 := by
        rw [show (m₁ : F) ^ ((q - 1) / 3) - ζ ^ (2 : ZMod 3).val =
            algebraMap (𝓞 F) F (m₁ ^ ((q - 1) / 3) - ζO ^ (2 : ZMod 3).val) by
              simp [hζO_coe],
          HeightOneSpectrum.valuation_lt_one_iff_mem]
        exact hmem
      have hlt' : Valued.v (algebraMap F (v.adicCompletion F) ((m₁ : F) ^ ((q - 1) / 3) - ζ ^ (2 : ZMod 3).val)) < 1 := by
        rwa [valued_algebraMap]
      simpa [toCompletionUnit, um, q, map_sub, map_pow] using hlt'
  -- Step 1: `a ≠ wm`
  have ha_ne_wm : a ≠ wm := by
    intro h
    have hma : m₁ ∈ a.asIdeal := by rw [h]; exact Ideal.mem_span_singleton_self m₁
    exact (hT.unit_above_pStar a ha_unram.1).1 hma
  -- Step 2: `hs a m₁ ρ ≠ 0`
  have hs_a_ne : hs a (toCompletionUnit a um) (toCompletionUnit a uρ) ≠ 0 := by
    have h3a : a.valuation F (3 : F) = 1 := by
      have hp3 : pStar ≠ 3 := by rintro rfl; norm_num at hmod24
      rw [show (3 : F) = ((3 : 𝓞 F) : F) from (map_ofNat (algebraMap (𝓞 F) F) 3).symm]
      apply valuation_eq_one_of_not_mem a
      intro h3mem
      have hcop3 : Nat.Coprime 3 pStar := (Nat.coprime_primes Nat.prime_three hp).mpr hp3.symm
      obtain ⟨r, s, hrs⟩ := (Nat.isCoprime_iff_coprime.mpr hcop3).map (Int.castRingHom (𝓞 F))
      apply a.isPrime.ne_top
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 F) = r * 3 + s * ((pStar : ℤ) : 𝓞 F) := by simpa using hrs.symm
      rw [this]
      exact a.asIdeal.add_mem (Ideal.mul_mem_left _ _ h3mem) (Ideal.mul_mem_left _ _ ha_unram.1)
    have hma_not : m₁ ∉ a.asIdeal := (hT.unit_above_pStar a ha_unram.1).1
    obtain ⟨k, hk⟩ := htame_exp a h3a hma_not
    have hk_ne : k ≠ 0 := by
      intro hk0
      rw [hk0, ZMod.val_zero, pow_zero] at hk
      have hm1 : (m₁ ^ ((pStar - 1) / 3) - 1 : 𝓞 F) ∈ a.asIdeal := by
        rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
        have hlt : Valued.v (algebraMap F (a.adicCompletion F) ((m₁ : F) ^ ((pStar - 1) / 3) - 1)) < 1 := by
          simpa [toCompletionUnit, um, ha_norm, map_sub, map_pow, map_one] using hk
        rwa [valued_algebraMap] at hlt
      have _ : a.asIdeal.IsMaximal := a.isMaximal
      let mk := Ideal.Quotient.mk a.asIdeal
      have hm_eq : mk m₁ = mk (tStar : 𝓞 F) := Ideal.Quotient.eq.mpr hT.res_m_at_a
      have ht1 : mk ((tStar : 𝓞 F) ^ ((pStar - 1) / 3) - 1) = 0 := by
        rw [map_sub, map_pow, ← hm_eq, ← map_pow, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm1
      have ht_mem : (((tStar ^ ((pStar - 1) / 3) : ℤ) - 1 : ℤ) : 𝓞 F) ∈ a.asIdeal := by
        simpa using Ideal.Quotient.eq_zero_iff_mem.mp ht1
      -- Since `(pStar : ℤ) ∈ a` and `a` is proper, `pStar ∣ (tStar ^ ((pStar - 1)/3) - 1)` in `ℤ`
      have hdvd_p : (pStar : ℤ) ∣ ((tStar : ℤ) ^ ((pStar - 1) / 3) - 1) := by
        by_contra hndvd
        have hcopZ : IsCoprime ((tStar : ℤ) ^ ((pStar - 1) / 3) - 1) (pStar : ℤ) :=
          ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd).symm
        obtain ⟨u, v, huv⟩ := hcopZ.map (Int.castRingHom (𝓞 F))
        apply a.isPrime.ne_top
        rw [Ideal.eq_top_iff_one]
        have : (1 : 𝓞 F) = u * (((tStar ^ ((pStar - 1) / 3) : ℤ) - 1 : ℤ) : 𝓞 F) +
            v * ((pStar : ℤ) : 𝓞 F) := by simpa using huv.symm
        rw [this]
        exact a.asIdeal.add_mem (Ideal.mul_mem_left _ _ ht_mem) (Ideal.mul_mem_left _ _ ha_unram.1)
      have hz0 : (((tStar : ℤ) ^ ((pStar - 1) / 3) - 1 : ℤ) : ZMod pStar) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_p
      push_cast at hz0
      exact hT.tStar_noncube (sub_eq_zero.mp hz0)
    obtain ⟨ε, hε, htame⟩ := H.tame
    have hval_m : Valued.v ((toCompletionUnit a um : (a.adicCompletion F)ˣ) : a.adicCompletion F) = 1 := by
      change Valued.v (algebraMap F (a.adicCompletion F) (m₁ : F)) = 1
      rw [valued_algebraMap]
      exact valuation_eq_one_of_not_mem a hma_not
    have hval_ρ : Valued.v ((toCompletionUnit a uρ : (a.adicCompletion F)ˣ) : a.adicCompletion F) =
        WithZero.coe (Multiplicative.ofAdd (-(1 : ℤ))) := by
      change Valued.v (algebraMap F (a.adicCompletion F) (ρ : F)) = _
      rw [valued_algebraMap]
      exact hρ_a
    rw [htame a h3a _ _ 1 k hval_m hval_ρ hk]
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    simp [hε, hk_ne]
  -- Step 3: `hs v m₁ ρ = 0` for all `v ∉ {a, wm}`
  have hs_off : ∀ v : Place F, v ≠ a → v ≠ wm →
      hs v (toCompletionUnit v um) (toCompletionUnit v uρ) = 0 := by
    intro v hva hvwm
    by_cases hvC : ((C : ℤ) : 𝓞 F) ∈ v.asIdeal
    · -- `v ∣ C, v ≠ a`: `m₁ ≡ 1 (mod C)` at `v`, so by Newton–Hensel `m₁` is a cube in `F_v`!
      have hdiff := hT.res_m_off_a v hvC hva
      have hvC_lt : v.valuation F (C : F) < v.valuation F (3 : F) ^ 2 := by
        obtain ⟨d, hd⟩ := h27C
        have hC3 : v.valuation F (C : F) ≤ v.valuation F (3 : F) ^ 3 := by
          have hCast : (C : F) = (3 : F) ^ 3 * (d : F) := by rw [hd]; push_cast; ring
          rw [hCast, map_mul]
          calc v.valuation F ((3 : F) ^ 3) * v.valuation F (d : F)
              ≤ v.valuation F ((3 : F) ^ 3) * 1 := mul_le_mul_of_nonneg_left (by
                have : (d : F) = algebraMap (𝓞 F) F (d : 𝓞 F) := by rw [map_natCast]
                rw [this]; exact v.valuation_le_one _) zero_le
            _ = v.valuation F (3 : F) ^ 3 := by rw [mul_one, map_pow]
        have h3le : v.valuation F (3 : F) ≤ 1 := by
          have : (3 : F) = algebraMap (𝓞 F) F 3 := by rw [map_ofNat]
          rw [this]; exact v.valuation_le_one 3
        rcases h3le.lt_or_eq with h3lt | h3eq
        · refine lt_of_le_of_lt hC3 ?_
          rw [pow_succ]
          have h3sq0 : 0 < v.valuation F (3 : F) ^ 2 := by
            have hne : v.valuation F (3 : F) ≠ 0 := by rw [Valuation.ne_zero_iff]; norm_num
            exact zero_lt_iff.mpr (pow_ne_zero 2 hne)
          simpa using mul_lt_mul_of_pos_left h3lt h3sq0
        · rw [h3eq, one_pow]
          have hCcast : (C : F) = algebraMap (𝓞 F) F ((C : ℤ) : 𝓞 F) := by
            rw [map_intCast, Int.cast_natCast]
          rw [hCcast, HeightOneSpectrum.valuation_lt_one_iff_mem]
          exact hvC
      have hz_lt : Valued.v (algebraMap F (v.adicCompletion F) (m₁ : F) - 1) <
          Valued.v (3 : v.adicCompletion F) ^ 2 := by
        have hL : Valued.v (algebraMap F (v.adicCompletion F) (m₁ : F) - 1) =
            v.valuation F ((m₁ : F) - 1) := by
          rw [← map_one (algebraMap F (v.adicCompletion F)), ← map_sub, valued_algebraMap]
        have hR : Valued.v (3 : v.adicCompletion F) = v.valuation F (3 : F) := by
          rw [show (3 : v.adicCompletion F) = algebraMap F (v.adicCompletion F) (3 : F) by rw [map_ofNat],
            valued_algebraMap]
        rw [hL, hR]
        exact lt_of_le_of_lt hdiff hvC_lt
      obtain ⟨w, hw⟩ := exists_cube_of_sub_one_lt_three_sq v hz_lt
      have hw0 : w ≠ 0 := by
        rintro rfl; rw [zero_pow (by norm_num)] at hw
        exact hmF ((algebraMap F (v.adicCompletion F)).injective (by simpa using hw.symm))
      have hunit : toCompletionUnit v um = (Units.mk0 w hw0) ^ 3 :=
        Units.ext (by simpa [toCompletionUnit, um] using hw.symm)
      rw [hunit]
      exact symbol_cube_left H v _ _
    · -- `v ∤ C` and `v ≠ (m₁)`: `v ∤ 3`, `v ∤ ρ`, `v ∤ m₁`, so `tame` gives `0`!
      have h3v : v.valuation F (3 : F) = 1 := by
        rw [show (3 : F) = ((3 : 𝓞 F) : F) from (map_ofNat (algebraMap (𝓞 F) F) 3).symm]
        apply valuation_eq_one_of_not_mem v
        intro h3m
        apply hvC
        obtain ⟨d, hd⟩ := h3C
        have : ((C : ℤ) : 𝓞 F) = (3 : 𝓞 F) * (d : 𝓞 F) := by rw [hd]; push_cast; ring
        rw [this]; exact Ideal.mul_mem_right _ _ h3m
      have hρv : ρ ∉ v.asIdeal := by
        intro hρm
        apply hvC
        have h1 : ((Ideal.absNorm (Ideal.span {ρ}) : ℕ) : 𝓞 F) ∈ v.asIdeal :=
          (Ideal.span_singleton_le_iff_mem _).2 hρm (Ideal.absNorm_mem _)
        rw [Ideal.absNorm_span_singleton] at h1
        obtain ⟨d, hd⟩ := hNC
        have : ((C : ℤ) : 𝓞 F) = ((Algebra.norm ℤ ρ).natAbs : 𝓞 F) * (d : 𝓞 F) := by
          rw [Int.cast_natCast, hd, Nat.cast_mul]
        rw [this]; exact Ideal.mul_mem_right _ _ h1
      have hmv : m₁ ∉ v.asIdeal := by
        intro hmm
        apply hvwm
        apply HeightOneSpectrum.ext
        exact ((span_isMaximal_of_prime_norm hT.prime_m).eq_of_le v.isPrime.ne_top
          ((Ideal.span_singleton_le_iff_mem _).2 hmm)).symm
      obtain ⟨k, hk⟩ := htame_exp v h3v hmv
      obtain ⟨ε, -, htame⟩ := H.tame
      have hval_m : Valued.v ((toCompletionUnit v um : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
        change Valued.v (algebraMap F (v.adicCompletion F) (m₁ : F)) = 1
        rw [valued_algebraMap]
        exact valuation_eq_one_of_not_mem v hmv
      have hval_ρ : Valued.v ((toCompletionUnit v uρ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
          WithZero.coe (Multiplicative.ofAdd (-(0 : ℤ))) := by
        change Valued.v (algebraMap F (v.adicCompletion F) (ρ : F)) = 1
        rw [valued_algebraMap]
        exact valuation_eq_one_of_not_mem v hρv
      rw [htame v h3v _ _ 0 k hval_m hval_ρ hk]
      simp
  -- Step 4: Two-place reciprocity gives `hs wm m₁ ρ = -hs a m₁ ρ ≠ 0`, so `ρ` is not a local cube at `wm`!
  have hs_wm_ne : hs wm (toCompletionUnit wm um) (toCompletionUnit wm uρ) ≠ 0 := by
    rw [symbol_two_places H um uρ ha_ne_wm.symm (fun v hv1 hv2 => hs_off v hv2 hv1)]
    exact neg_ne_zero.mpr hs_a_ne
  rintro ⟨t, ht⟩
  have ht0 : t ≠ 0 := by
    rintro rfl; rw [zero_pow (by norm_num)] at ht
    exact hρF ((algebraMap F (wm.adicCompletion F)).injective (by simpa using ht))
  have hunit : toCompletionUnit wm uρ = (Units.mk0 t ht0) ^ 3 :=
    Units.ext (by simpa [toCompletionUnit, uρ] using ht)
  rw [hunit] at hs_wm_ne
  exact hs_wm_ne (symbol_cube_right H wm _ _)

section Prop22Carrier

variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (s : ℕ)
  [Fact (¬ IsSquare (s : K))]

/-- **Corrected marked carrier on a Proposition 2.2 datum.** Uses the genuine `carrierOf` record
over `F = K(√s, ζ₃)` with `B = ρ m₁ n₁ l₁` and `p_* ≡ 1 (mod 24)`. -/
noncomputable abbrev carrierProp22 {hK : ThreeIsogenyKummerMap} (D : Prop22Datum K s hK)
    (m₁ n₁ l₁ : 𝓞 (FF K s)) (hB : ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0) :
    MarkedCarrier (ofNumberField K) :=
  carrierOf K s ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) hB D.pStar D.hp

/-- **Theorem 2.3, Step 1 (corrected, paper-faithful):** from `External.ABHS_Proposition_3_1` and
a `Prop22Datum`, constructs `(t_*, m₁, n₁, l₁)`, `B = ρ m₁ n₁ l₁` with `SinglePlaceMark` at `a`,
the `TerminalPrimeTriple` record, `P_* ≠ 0`, AND local Kummer equality `W_v(B) = W_v(ρ)` at all
`v ∣ C`. -/
theorem step1_prop22 (habhs : ABHS_Proposition_3_1) {hK : ThreeIsogenyKummerMap}
    (D : Prop22Datum K s hK) :
    let C := 54 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs
    ∃ (tStar : ℕ) (m₁ n₁ l₁ : 𝓞 (FF K s))
      (hB : ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0),
      Prop22TerminalTripleSpec D.pStar C tStar D.a D.ρ m₁ n₁ l₁ ∧
      SinglePlaceMark (carrierProp22 K s D m₁ n₁ l₁ hB) ∧
      (∀ v : Place (FF K s), ((C : ℤ) : 𝓞 (FF K s)) ∈ v.asIdeal →
        KummerImage (algebraMap (FF K s) (v.adicCompletion (FF K s))
          ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s)) =
          KummerImage (algebraMap (FF K s) (v.adicCompletion (FF K s)) (D.ρ : FF K s))) ∧
      ∃ T : TerminalPrimeTriple (ofNumberField K) (carrierProp22 K s D m₁ n₁ l₁ hB),
        T.C = C ∧ T.rho = (D.ρ : FF K s) ∧ T.m1 = (m₁ : FF K s) ∧ T.n1 = (n₁ : FF K s) ∧
        T.l1 = (l₁ : FF K s) ∧ terminalPoint T ≠ 0 := by
  classical
  intro C
  obtain ⟨tStar, m₁, n₁, l₁, hT⟩ :=
    prop22TerminalTriple_of_abhs habhs D.hp D.hmod24 D.a D.ha_unram D.ha_norm D.ρ D.hρ_ne
  have hne0 : ∀ z : 𝓞 (FF K s), (Ideal.absNorm (Ideal.span {z})).Prime → z ≠ 0 := by
    rintro z hz rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.absNorm_bot] at hz
    exact Nat.not_prime_zero hz
  have hm0 := hne0 _ hT.prime_m
  have hn0 := hne0 _ hT.prime_n
  have hl0 := hne0 _ hT.prime_l
  have hB : ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero D.hρ_ne hm0) hn0) hl0
  have hmarkB : MarkAt D.pStar ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) := by
    refine ⟨D.a, D.ha_unram.1, ?_, fun b hb hba => ?_⟩
    · obtain ⟨hm, hn', hl⟩ := hT.unit_above_pStar D.a D.ha_unram.1
      push_cast
      rw [map_mul, map_mul, map_mul, D.hρ_mark_a, valuation_eq_one_of_not_mem D.a hm,
        valuation_eq_one_of_not_mem D.a hn', valuation_eq_one_of_not_mem D.a hl]
      simp
    · obtain ⟨hm, hn', hl⟩ := hT.unit_above_pStar b hb
      push_cast
      rw [map_mul, map_mul, map_mul, D.hρ_mark_other b hb hba, valuation_eq_one_of_not_mem b hm,
        valuation_eq_one_of_not_mem b hn', valuation_eq_one_of_not_mem b hl]
      simp
  have h27C : 27 ∣ C := ⟨2 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs, by simp only [C]; ring⟩
  have hNpos : 0 < Algebra.norm ℤ D.ρ := norm_pos_of_isTotallyComplex D.hρ_ne
  have hCpos : 0 < C := Nat.mul_pos (Nat.mul_pos (by norm_num) D.hp.pos) (Int.natAbs_pos.mpr hNpos.ne')
  let T : TerminalPrimeTriple (ofNumberField K) (carrierProp22 K s D m₁ n₁ l₁ hB) :=
    { C := C
      C_pos := hCpos
      three_dvd_C := ⟨18 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs, by simp only [C]; ring⟩
      six_dvd_C := ⟨9 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs, by simp only [C]; ring⟩
      rho := (D.ρ : FF K s)
      rho_ne_zero := by exact_mod_cast D.hρ_ne
      beta := (C : FF K s) ^ 3 * (D.ρ : FF K s)
      beta_eq := rfl
      m1 := (m₁ : FF K s)
      n1 := (n₁ : FF K s)
      l1 := (l₁ : FF K s)
      m1_ne_zero := by exact_mod_cast hm0
      n1_ne_zero := by exact_mod_cast hn0
      l1_ne_zero := by exact_mod_cast hl0
      linear_relation := by
        have h := congrArg (fun z : 𝓞 (FF K s) => (z : FF K s)) hT.linear
        simp only [C] at h ⊢
        push_cast at h ⊢
        simp only [map_ofNat] at h
        linear_combination h
      curve_coeff := by
        change ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) = _
        push_cast; ring }
  refine ⟨tStar, m₁, n₁, l₁, hB, hT,
    singlePlaceMark_carrierOf K s _ hB D.pStar D.hp hmarkB,
    kummerImage_B_eq_rho_at_C h27C hT,
    ⟨T, rfl, rfl, rfl, rfl, rfl, terminalPoint_ne_zero T⟩⟩

/-- **Automatic `r₀ ≥ 1` and `SelmerUpperBound` on `carrierProp22`!**
Given a `Prop22Datum` and a `LocalLineSelmerSetup` comparing `S(ρ)` to `S(B)` across the 3 terminal
places `((m₁), (n₁), (l₁))` (with coordinate `0` testing local cubeness at `(m₁)`), we
automatically discharge `dim S(ρ) ≤ 1` (from `D`), `r₀ = dim(im ev) ≥ 1` (from
`not_localCube_rho_at_m1` + `X.classical.cubicReciprocity`!), and `kummerHom ∈ S(B)`. -/
theorem selmerUpperBound_prop22 (X : ExternalInputs) (D : Prop22Datum K s X.classical.kummerMap)
    {tStar : ℕ} {m₁ n₁ l₁ : 𝓞 (FF K s)}
    (hT : Prop22TerminalTripleSpec D.pStar (54 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs) tStar D.a D.ρ m₁ n₁ l₁)
    (hB : ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (L : LocalLineSelmerSetup (Fin 3) (CubeClass (FF K s)))
    (hLS : L.S = selmerSubmodule X.classical.kummerMap (zeta_eq K s) (D.ρ : FF K s) (by exact_mod_cast D.hρ_ne))
    (hLS' : L.S' = selmerSubmodule X.classical.kummerMap (zeta_eq K s) _ hB)
    [FiniteDimensional F3 L.S']
    (hCube0 : ∀ u : (FF K s)ˣ, L.localCube 0 (cubeClass u) →
      ∃ t : (placeOf m₁ hT.prime_m).adicCompletion (FF K s),
        algebraMap (FF K s) ((placeOf m₁ hT.prime_m).adicCompletion (FF K s)) (u : FF K s) = t ^ 3)
    (hRec : ∀ x : L.S, ∀ y : L.S', Sec2_SelmerComparison.dotProduct (L.ev x) (L.nu y) = 0) :
    SelmerUpperBound (carrierProp22 K s D m₁ n₁ l₁ hB) X.classical.kummerMap (zeta_eq K s) := by
  have _ : FiniteDimensional F3 L.S := by rw [hLS]; exact D.hρ_selmer_fd
  have hS : Module.finrank F3 L.S ≤ 1 := by rw [hLS]; exact D.hρ_selmer_dim
  -- Automatic `r₀ ≥ 1` from `not_localCube_rho_at_m1`!
  have hr₀ : 1 ≤ Module.finrank F3 (LinearMap.range L.ev) := by
    obtain ⟨hs, H⟩ := X.classical.cubicReciprocity (FF K s) (zeta K s) (zeta_eq K s)
    have hρF : (D.ρ : FF K s) ≠ 0 := by exact_mod_cast D.hρ_ne
    let uρ : (FF K s)ˣ := Units.mk0 (D.ρ : FF K s) hρF
    have hmem : cubeClass uρ ∈ L.S := by
      rw [hLS]
      exact self_mem_selmerSubmodule X.classical.kummerMap (zeta_eq K s) hρF
    have hev_ne : L.ev ⟨cubeClass uρ, hmem⟩ ≠ 0 := by
      intro h0
      have h00 : L.ev ⟨cubeClass uρ, hmem⟩ 0 = 0 := congrFun h0 0
      have hlc : L.localCube 0 (cubeClass uρ) := (L.ev_zero_iff ⟨cubeClass uρ, hmem⟩ 0).mp h00
      exact not_localCube_rho_at_m1 (zeta_eq K s) H D.hp D.hmod24 D.a D.ha_unram D.ha_norm
        D.hρ_ne D.hρ_mark_a hT (hCube0 uρ hlc)
    have hpos : 0 < Module.finrank F3 (LinearMap.range L.ev) := by
      have hnt : Nontrivial (LinearMap.range L.ev) :=
        ⟨⟨⟨L.ev ⟨cubeClass uρ, hmem⟩, ⟨_, rfl⟩⟩, 0, fun h => hev_ne (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    exact hpos
  refine selmerUpperBound_of_comparison (carrierProp22 K s D m₁ n₁ l₁ hB)
    X.classical.kummerMap (zeta_eq K s) L hS hr₀ hRec ?_
  intro P
  rw [hLS']
  exact kummerHom_mem_selmer (carrierProp22 K s D m₁ n₁ l₁ hB) X.classical.kummerMap (zeta_eq K s) P

/-- **Theorem 2.3, Step 2 (`finrank ℤ E_B(F) = 2`) on the corrected Proposition 2.2 carrier.** -/
theorem step2_rank_two_prop22 (X : ExternalInputs) (D : Prop22Datum K s X.classical.kummerMap)
    {tStar : ℕ} {m₁ n₁ l₁ : 𝓞 (FF K s)}
    (hT : Prop22TerminalTripleSpec D.pStar (54 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs) tStar D.a D.ρ m₁ n₁ l₁)
    (hB : ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (T : TerminalPrimeTriple (ofNumberField K) (carrierProp22 K s D m₁ n₁ l₁ hB))
    (hρ : T.rho = (D.ρ : FF K s)) (hm : T.m1 = (m₁ : FF K s)) (hn : T.n1 = (n₁ : FF K s))
    (hSel : SelmerUpperBound (carrierProp22 K s D m₁ n₁ l₁ hB) X.classical.kummerMap (zeta_eq K s)) :
    Module.finrank ℤ (carrierProp22 K s D m₁ n₁ l₁ hB).points = 2 := by
  have hz : (carrierProp22 K s D m₁ n₁ l₁ hB).zeta ^ 2 +
      (carrierProp22 K s D m₁ n₁ l₁ hB).zeta + 1 = 0 := zeta_eq K s
  have hell : (markedCurve ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s)).IsElliptic :=
    model_isElliptic hB
  have hMW : Module.Finite ℤ (carrierProp22 K s D m₁ n₁ l₁ hB).points :=
    X.classical.mordellWeil (FF K s) (markedCurve _)
  set wm := placeOf m₁ hT.prime_m
  set wn := placeOf n₁ hT.prime_n
  have hρm : wm.valuation (FF K s) (D.ρ : FF K s) = 1 :=
    valuation_eq_one_of_not_mem wm hT.rho_unit.1
  have hρn : wn.valuation (FF K s) (D.ρ : FF K s) = 1 :=
    valuation_eq_one_of_not_mem wn hT.rho_unit.2.1
  have hmm : wm.valuation (FF K s) (m₁ : FF K s) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
    valuation_placeOf_self m₁ hT.prime_m
  have hnn : wn.valuation (FF K s) (n₁ : FF K s) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
    valuation_placeOf_self n₁ hT.prime_n
  have hnm : wm.valuation (FF K s) (n₁ : FF K s) = 1 :=
    valuation_eq_one_of_not_mem wm (not_mem_span_of_ne hT.prime_m hT.prime_n hT.ne_mn)
  have hlm : wm.valuation (FF K s) (l₁ : FF K s) = 1 :=
    valuation_eq_one_of_not_mem wm (not_mem_span_of_ne hT.prime_m hT.prime_l hT.ne_ml)
  have hmn : wn.valuation (FF K s) (m₁ : FF K s) = 1 :=
    valuation_eq_one_of_not_mem wn (not_mem_span_of_ne hT.prime_n hT.prime_m hT.ne_mn.symm)
  have hln : wn.valuation (FF K s) (l₁ : FF K s) = 1 :=
    valuation_eq_one_of_not_mem wn (not_mem_span_of_ne hT.prime_n hT.prime_l hT.ne_nl)
  have hTval : (kummerUnit (carrierProp22 K s D m₁ n₁ l₁ hB)
      (kernelPointNegB (carrierProp22 K s D m₁ n₁ l₁ hB)) : FF K s) =
      -((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) := by
    change (if -((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) = 0 then _ else _) = _
    simp only [neg_eq_zero, hB, ↓reduceIte]
  have hy0 : T.point.2 ≠ 0 := by
    change T.rho * T.m1 * T.n1 ^ 2 ≠ 0
    exact mul_ne_zero (mul_ne_zero T.rho_ne_zero T.m1_ne_zero) (pow_ne_zero _ T.n1_ne_zero)
  have hPval : (kummerUnit (carrierProp22 K s D m₁ n₁ l₁ hB) (terminalPoint T) : FF K s) =
      (D.ρ : FF K s) * (m₁ : FF K s) * (n₁ : FF K s) ^ 2 := by
    change (if T.point.2 = 0 then _ else T.point.2) = _
    simp only [hy0, ↓reduceIte]
    change T.rho * T.m1 * T.n1 ^ 2 = _
    rw [hρ, hm, hn]
  have e2 : (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) : WithZero (Multiplicative ℤ)) ^ 2 =
      WithZero.coe (Multiplicative.ofAdd (-(2 : ℤ))) := by
    rw [← WithZero.coe_pow]; rfl
  refine rank_two_of_selmer (carrierProp22 K s D m₁ n₁ l₁ hB) X.classical.kummerMap hz hSel wm wn
    (kernelPointNegB (carrierProp22 K s D m₁ n₁ l₁ hB)) (terminalPoint T) ?_ ?_ ?_ ?_
  · rw [kummerHom_apply, cubeClassValuation_of_value wm _ 1]
    · simp
    · rw [hTval, Valuation.map_neg]; push_cast
      simp only [map_mul, hρm, hmm, hnm, hlm, one_mul, mul_one]
  · rw [kummerHom_apply, cubeClassValuation_of_value wn _ 1]
    · simp
    · rw [hTval, Valuation.map_neg]; push_cast
      simp only [map_mul, hρn, hmn, hnn, hln, one_mul, mul_one]
  · rw [kummerHom_apply, cubeClassValuation_of_value wm _ 1]
    · simp
    · rw [hPval]
      simp only [map_mul, map_pow, hρm, hmm, hnm, one_mul, mul_one, one_pow]
  · rw [kummerHom_apply, cubeClassValuation_of_value wn _ 2]
    · simp
    · rw [hPval]
      simp only [map_mul, map_pow, hρn, hmn, hnn, one_mul, mul_one, e2]

end Prop22Carrier

end Prop22Step1

/-! ## Section 4: Unconditional proof of `PrimeToThreeTorsionFree` and `PrimeToSixTorsionFree`

Implementing Theorem 2.3, Step 3 globally over the degree-3 number field `L = F(B^{1/3})`:
using ONLY `External.FormalLogIntegrality` and Mathlib, we prove that if `v` is ANY finite place
of `F ∋ ζ₃` with `v(B) = 1` and `v(3) = 1`, then for every prime `p ≠ 3` with `v(p) = 1`,
`E_B(F)` has NO nonzero `p`-torsion! Combining TWO such places lying over distinct rational
primes (namely `(m₁)` and `(n₁)`!) eliminates `PrimeToSixTorsionFree` and `PrimeToThreeTorsionFree`
COMPLETELY with zero residual torsion hypothesis! -/

section UnconditionalTorsion

section GeneralDichotomy

variable {L : Type} [Field L] [NumberField L]

private theorem eq_one_of_pow_three' {a : WithZero (Multiplicative ℤ)} (h : a ^ 3 = 1) : a = 1 := by
  rcases lt_trichotomy a 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

private theorem valuation_zeta' {ζ : L} (hz : ζ ^ 2 + ζ + 1 = 0) (v : Place L) :
    v.valuation L ζ = 1 := by
  apply eq_one_of_pow_three'
  rw [← map_pow, show ζ ^ 3 = 1 by linear_combination (ζ - 1) * hz, map_one]

theorem valuation_one_sub_zeta' {ζ : L} (hz : ζ ^ 2 + ζ + 1 = 0) (v : Place L)
    (h3 : v.valuation L (3 : L) = 1) : v.valuation L (1 - ζ) = 1 := by
  have hζ := valuation_zeta' hz v
  have hle : ∀ a : L, v.valuation L a = 1 → v.valuation L (1 - a) ≤ 1 := fun a ha =>
    (Valuation.map_sub _ _ _).trans (by rw [map_one, ha, max_self])
  have h1 := hle ζ hζ
  have h2 := hle (ζ ^ 2) (by rw [map_pow, hζ, one_pow])
  have hprod : v.valuation L (1 - ζ) * v.valuation L (1 - ζ ^ 2) = 1 := by
    rw [← map_mul, show (1 - ζ) * (1 - ζ ^ 2) = 3 by linear_combination (ζ - 2) * hz, h3]
  rcases h1.lt_or_eq with h1 | h1
  · exact absurd hprod (ne_of_lt (mul_lt_of_lt_of_le_one h1 h2))
  · exact h1

private theorem valuation_two_y_add' {A x y : L} (v : Place L) (hA : v.valuation L A = 1)
    (heq : y * (y + A) = x ^ 3) (hx : v.valuation L x < 1) :
    v.valuation L (2 * y + A) = 1 := by
  have hx3 : v.valuation L (y * (y + A)) < 1 := by
    rw [heq, map_pow]; exact pow_lt_one₀ zero_le hx (by norm_num)
  have hy : v.valuation L y ≤ 1 := by
    by_contra hy
    have hy' := not_le.1 hy
    have hyA : v.valuation L (y + A) = v.valuation L y :=
      Valuation.map_add_eq_of_lt_left _ (hA ▸ hy')
    rw [map_mul, hyA] at hx3
    exact absurd hx3 (not_lt.2 (one_le_mul_of_one_le_of_one_le hy'.le hy'.le))
  have h2 : 2 * y + A = y + (y + A) := by ring
  rcases hy.lt_or_eq with hy1 | hy1
  · have hyA : v.valuation L (y + A) = 1 := by
      rw [add_comm, Valuation.map_add_eq_of_lt_left _ (hA ▸ hy1), hA]
    rw [h2, Valuation.map_add_eq_of_lt_right _ (hyA ▸ hy1), hyA]
  · have hyA : v.valuation L (y + A) < 1 := by
      rw [map_mul, hy1, one_mul] at hx3; exact hx3
    rw [h2, Valuation.map_add_eq_of_lt_left _ (hy1 ▸ hyA), hy1]

private theorem one_le_of_le_sq' {T : WithZero (Multiplicative ℤ)} (hT : T ≠ 0) (h : T ≤ T ^ 2) :
    1 ≤ T := by
  by_contra h'
  have h0 : 0 < T := zero_lt_iff.2 hT
  have := mul_lt_mul_of_pos_left (not_le.1 h') h0
  rw [mul_one, ← pow_two] at this
  exact absurd h (not_le.2 this)

private theorem kernel_valuations' {B : L} (v : Place L) (hB : v.valuation L B = 1) {x y : L}
    (heq : y * (y + B) = x ^ 3) (hx : 1 < v.valuation L x) :
    1 < v.valuation L y ∧ v.valuation L y ^ 2 = v.valuation L x ^ 3 := by
  have hx3 : 1 < v.valuation L x ^ 3 := one_lt_pow₀ hx (by norm_num)
  have hy : 1 < v.valuation L y := by
    by_contra hy
    have hy' := not_lt.1 hy
    have hyB : v.valuation L (y + B) ≤ 1 :=
      (Valuation.map_add _ _ _).trans (max_le hy' hB.le)
    have : v.valuation L (y * (y + B)) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' hy' hyB
    rw [heq, map_pow] at this
    exact absurd this (not_le.2 hx3)
  refine ⟨hy, ?_⟩
  have hyB : v.valuation L (y + B) = v.valuation L y :=
    Valuation.map_add_eq_of_lt_left _ (hB ▸ hy)
  have := congrArg (v.valuation L) heq
  rw [map_mul, hyB, map_pow] at this
  rw [pow_two, this]

theorem kernelOfReduction_torsionFree_general (hF : FormalLogIntegrality) [DecidableEq L]
    (B : L) (v : Place L) (hB : v.valuation L B = 1) (h3 : v.valuation L (3 : L) = 1)
    (P : (markedCurve B).toAffine.Point) (hP : InKernelOfReduction v B P) (n : ℤ)
    (hn : v.valuation L (n : L) = 1) (hnP : n • P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    exfalso
    have hx : 1 < v.valuation L x := hP
    have heq : y * (y + B) = x ^ 3 := (model_equation B x y).1 h.1
    obtain ⟨hy, hyx⟩ := kernel_valuations' v hB heq hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    have key := (hF L B v hB h3).2.2.2 n (.some x y h) hP
    rw [hnP] at key
    change v.valuation L (0 - (n : L) * (-x / y)) ≤ v.valuation L (-x / y) ^ 2 at key
    rw [zero_sub, Valuation.map_neg, map_mul, hn, one_mul] at key
    have ht0 : v.valuation L (-x / y) ≠ 0 := by simp [hx0, hy0]
    have h1 := one_le_of_le_sq' ht0 key
    have h2 : 1 < v.valuation L (-x / y) ^ 2 * v.valuation L x :=
      one_lt_mul (one_le_pow₀ h1) hx
    have h3' : v.valuation L (-x / y) ^ 2 * v.valuation L x = 1 := by
      rw [map_div₀, Valuation.map_neg, div_pow, div_mul_eq_mul_div, ← pow_succ, hyx,
        div_self (pow_ne_zero _ (by simpa using hx0))]
    exact (ne_of_gt h2) h3'

private noncomputable def scaleToGeneral {K' : Type} [Field K'] [DecidableEq K'] (B C a b : K')
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 3 = b ^ 2) (hC : b * B = C) :
    (markedCurve B).toAffine.Point →+ (markedCurve C).toAffine.Point :=
  hC ▸ scale B a b ha hb hab

/-- CM endomorphism `[ζ](x, y) = (ζ x, y)` on `E_B(L)` for any field `L` with `ζ² + ζ + 1 = 0`. -/
noncomputable def cmGeneral {K' : Type} [Field K'] [DecidableEq K'] (ζ B : K')
    (hz : ζ ^ 2 + ζ + 1 = 0) :
    (markedCurve B).toAffine.Point →+ (markedCurve B).toAffine.Point :=
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hz
  have hζ3 : ζ ^ 3 = (1 : K') ^ 2 := by linear_combination (ζ - 1) * hz
  scaleToGeneral B B ζ 1 hζ0 one_ne_zero hζ3 (one_mul B)

theorem cmGeneral_some {K' : Type} [Field K'] [DecidableEq K'] (ζ B : K')
    (hz : ζ ^ 2 + ζ + 1 = 0) {x y : K'} (h : (markedCurve B).toAffine.Nonsingular x y)
    (h' : (markedCurve B).toAffine.Nonsingular (ζ * x) y) :
    cmGeneral ζ B hz (.some x y h) = .some (ζ * x) y h' := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hz
  have hζ3 : ζ ^ 3 = (1 : K') ^ 2 := by linear_combination (ζ - 1) * hz
  have hfun : ∀ (C : K') (hC : 1 * B = C) (P : (markedCurve B).toAffine.Point),
      match P, scaleToGeneral B C ζ 1 hζ0 one_ne_zero hζ3 hC P with
      | .zero, .zero => True
      | .some x₁ y₁ _, .some x₂ y₂ _ => x₂ = ζ * x₁ ∧ y₂ = y₁
      | _, _ => False := by
    intro C hC P
    subst hC
    cases P with
    | zero => trivial
    | some x₁ y₁ h₁ => exact ⟨rfl, one_mul y₁⟩
  have hspec := hfun B (one_mul B) (.some x y h)
  unfold cmGeneral
  cases hQ : scaleToGeneral B B ζ 1 hζ0 one_ne_zero hζ3 (one_mul B) (.some x y h) with
  | zero => rw [hQ] at hspec; exact False.elim hspec
  | some x₂ y₂ h₂ =>
    rw [hQ] at hspec
    rcases hspec with ⟨rfl, rfl⟩
    rfl

/-- **General local torsion dichotomy** over ANY number field `L ∋ ζ₃`, from `FormalLogIntegrality`
alone: at a place `v ∤ 3` with `v(B) = 1`, any torsion point `(x, y) ∈ E_B(L)` of `v`-unit order
satisfies `x = 0 ∨ v(x) = 1`. -/
theorem torsion_dichotomy_general (hF : FormalLogIntegrality) [DecidableEq L]
    {ζ B : L} (hz : ζ ^ 2 + ζ + 1 = 0) (v : Place L) (hB : v.valuation L B = 1)
    (h3 : v.valuation L (3 : L) = 1) {x y : L} (h : (markedCurve B).toAffine.Nonsingular x y)
    (n : ℤ) (hn : v.valuation L (n : L) = 1)
    (hnQ : n • (.some x y h : (markedCurve B).toAffine.Point) = 0) :
    x = 0 ∨ v.valuation L x = 1 := by
  have hint : v.valuation L x ≤ 1 := by
    by_contra hx
    exact WeierstrassCurve.Affine.Point.some_ne_zero h
      (kernelOfReduction_torsionFree_general hF B v hB h3 _ (not_le.1 hx) n hn hnQ)
  rcases hint.lt_or_eq with hxlt | hxeq
  · left
    by_contra hx0
    have hB0 : B ≠ 0 := by rintro rfl; simp at hB
    have heq : y * (y + B) = x ^ 3 := (model_equation B x y).1 h.1
    have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hz
    have hζ1 : ζ ≠ 1 := by rintro rfl; norm_num at hz
    have heq' : y * (y + B) = (ζ * x) ^ 3 := by rw [mul_pow, hζ3, one_mul, heq]
    have h' : (markedCurve B).toAffine.Nonsingular (ζ * x) y := model_nonsingular hB0 heq'
    have hcm : cmGeneral ζ B hz (.some x y h) = .some (ζ * x) y h' :=
      cmGeneral_some ζ B hz h h'
    have hxne : x ≠ ζ * x := by
      intro hxx
      apply hζ1
      have : (ζ - 1) * x = 0 := by linear_combination -hxx
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hx0)
    -- `P - [ζ]P` lies in the kernel of reduction
    set Q : (markedCurve B).toAffine.Point := .some x y h - cmGeneral ζ B hz (.some x y h)
    have hQ_ker : InKernelOfReduction v B Q := by
      rw [show Q = .some x y h + -(cmGeneral ζ B hz (.some x y h)) from sub_eq_add_neg _ _,
        hcm, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.add_some (fun hh => hxne hh.1)]
      change 1 < v.valuation L ((markedCurve B).toAffine.addX x (ζ * x)
        ((markedCurve B).toAffine.slope x (ζ * x) y ((markedCurve B).toAffine.negY (ζ * x) y)))
      rw [WeierstrassCurve.Affine.slope_of_X_ne hxne]
      simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, markedCurve]
      have hvx0 : v.valuation L x ≠ 0 := by simpa using hx0
      have h1ζ := valuation_one_sub_zeta' hz v h3
      have hℓ : v.valuation L ((2 * y + B) / ((1 - ζ) * x)) * v.valuation L x = 1 := by
        rw [map_div₀, map_mul, h1ζ, one_mul, valuation_two_y_add' v hB heq hxlt, one_div,
          inv_mul_cancel₀ hvx0]
      have hℓ2 : 1 < v.valuation L (((2 * y + B) / ((1 - ζ) * x)) ^ 2) := by
        rw [map_pow]
        by_contra hle
        have hlt : v.valuation L ((2 * y + B) / ((1 - ζ) * x)) ^ 2 * v.valuation L x ^ 2 < 1 :=
          mul_comm (v.valuation L x ^ 2) _ ▸
            mul_lt_of_lt_of_le_one (pow_lt_one₀ zero_le hxlt (by norm_num)) (not_lt.1 hle)
        rw [← mul_pow, hℓ, one_pow] at hlt
        exact lt_irrefl _ hlt
      have hsmall : v.valuation L ((1 + ζ) * x) < 1 := by
        rw [map_mul]
        have : v.valuation L (1 + ζ) ≤ 1 :=
          (Valuation.map_add _ _ _).trans (by rw [map_one, valuation_zeta' hz v, max_self])
        rw [mul_comm]; exact mul_lt_of_lt_of_le_one hxlt this
      have key : 1 < v.valuation L (((2 * y + B) / ((1 - ζ) * x)) ^ 2 - (1 + ζ) * x) := by
        rw [Valuation.map_sub_eq_of_lt_left _ (hsmall.trans hℓ2)]; exact hℓ2
      convert key using 2
      have h1ζ0 : (1 - ζ) ≠ 0 := sub_ne_zero.2 (Ne.symm hζ1)
      field_simp
      ring
    have hnQ' : n • Q = 0 := by
      simp only [Q, smul_sub, ← map_zsmul, hnQ, map_zero, sub_self]
    have hQ0 : Q = 0 := kernelOfReduction_torsionFree_general hF B v hB h3 Q hQ_ker n hn hnQ'
    have heqP : (.some x y h : (markedCurve B).toAffine.Point) = .some (ζ * x) y h' := by
      rw [← hcm]; exact sub_eq_zero.mp hQ0
    exact hxne (WeierstrassCurve.Affine.Point.some.inj heqP).1
  · exact Or.inr hxeq

end GeneralDichotomy

section RamifiedCubicStep3

/-- Base change of points of `y(y + B) = x³` along a field embedding `F →+* L`. -/
private theorem map_nonsingular {F L : Type} [Field F] [Field L] (f : F →+* L)
    {B x y : F} (h : (markedCurve B).toAffine.Nonsingular x y) :
    (markedCurve (f B)).toAffine.Nonsingular (f x) (f y) := by
  change (model B).toAffine.Nonsingular x y at h
  change (model (f B)).toAffine.Nonsingular (f x) (f y)
  rw [WeierstrassCurve.Affine.nonsingular_iff', model_equation] at h ⊢
  simp only [model, zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero] at h ⊢
  refine ⟨?_, h.2.imp ?_ ?_⟩
  · have := congrArg f h.1; simpa using this
  · intro hx
    have h0 : f (3 * x ^ 2) ≠ 0 := (map_ne_zero f).mpr hx
    rw [map_mul, map_ofNat, map_pow] at h0
    exact h0
  · intro hy
    have h0 : f (2 * y + B) ≠ 0 := (map_ne_zero f).mpr hy
    rw [map_add, map_mul, map_ofNat] at h0
    exact h0

/-- Base-change homomorphism `E_B(F) →+ E_{f(B)}(L)` along a field homomorphism `f : F →+* L`. -/
noncomputable def mapPoint {F L : Type} [Field F] [Field L] [DecidableEq F] [DecidableEq L]
    (f : F →+* L) (B : F) :
    (markedCurve B).toAffine.Point →+ (markedCurve (f B)).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (f x) (f y) (map_nonsingular f h)
  map_zero' := rfl
  map_add' P Q := by
    cases P with
    | zero => simp [← WeierstrassCurve.Affine.Point.zero_def]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp [← WeierstrassCurve.Affine.Point.zero_def]
      | some x₂ y₂ h₂ =>
        have hneg : ∀ x y : F, (markedCurve (f B)).toAffine.negY (f x) (f y) =
            f ((markedCurve B).toAffine.negY x y) := fun x y => by
          simp [WeierstrassCurve.Affine.negY, markedCurve]
        have hvert : (f x₁ = f x₂ ∧ f y₁ = (markedCurve (f B)).toAffine.negY (f x₂) (f y₂)) ↔
            (x₁ = x₂ ∧ y₁ = (markedCurve B).toAffine.negY x₂ y₂) := by
          rw [hneg, f.injective.eq_iff, f.injective.eq_iff]
        by_cases hv : x₁ = x₂ ∧ y₁ = (markedCurve B).toAffine.negY x₂ y₂
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hv.1 hv.2,
            WeierstrassCurve.Affine.Point.add_of_Y_eq (hvert.mpr hv).1 (hvert.mpr hv).2]
          rfl
        · rw [WeierstrassCurve.Affine.Point.add_some hv,
            WeierstrassCurve.Affine.Point.add_some (hvert.not.mpr hv),
            WeierstrassCurve.Affine.Point.some.injEq]
          have hslope : (markedCurve (f B)).toAffine.slope (f x₁) (f x₂) (f y₁) (f y₂) =
              f ((markedCurve B).toAffine.slope x₁ x₂ y₁ y₂) := by
            by_cases hx : x₁ = x₂
            · have hfx : f x₁ = f x₂ := congrArg f hx
              have hy : y₁ ≠ (markedCurve B).toAffine.negY x₂ y₂ := fun h => hv ⟨hx, h⟩
              have hfy : f y₁ ≠ (markedCurve (f B)).toAffine.negY (f x₂) (f y₂) := by
                rw [hneg]; exact fun h => hy (f.injective h)
              rw [WeierstrassCurve.Affine.slope_of_Y_ne hfx hfy,
                WeierstrassCurve.Affine.slope_of_Y_ne hx hy, hneg]
              simp [markedCurve, map_ofNat]
            · have hfx : f x₁ ≠ f x₂ := fun h => hx (f.injective h)
              rw [WeierstrassCurve.Affine.slope_of_X_ne hfx,
                WeierstrassCurve.Affine.slope_of_X_ne hx]
              simp
          constructor
          · rw [hslope]; simp [WeierstrassCurve.Affine.addX, markedCurve]
          · rw [hslope]; simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.addX, markedCurve]

/-- A point with `x = 0` on `y(y + B) = x³` has order dividing `3` (`3 • P = 0`). -/
theorem three_smul_eq_zero_of_x_eq_zero {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {B y : F} (h : (markedCurve B).toAffine.Nonsingular 0 y) :
    (3 : ℕ) • (WeierstrassCurve.Affine.Point.some 0 y h : (markedCurve B).toAffine.Point) = 0 := by
  have heq : y * (y + B) = 0 := by simpa using (model_equation B 0 y).mp h.1
  have hB0 : B ≠ 0 := by
    intro hB
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    subst hB
    simp [markedCurve] at h
    have hy0 : y = 0 := by
      have : y * y = 0 := by simpa using heq
      exact mul_self_eq_zero.mp this
    subst hy0
    simp at h
  have hadd_self : ∀ {y₀ : F} (h₀ : (markedCurve B).toAffine.Nonsingular 0 y₀)
      (hy₀ : y₀ = 0 ∨ y₀ = -B),
      (WeierstrassCurve.Affine.Point.some 0 y₀ h₀ : (markedCurve B).toAffine.Point) +
        .some 0 y₀ h₀ = -(.some 0 y₀ h₀) := by
    intro y₀ h₀ hy₀
    have hny : y₀ ≠ (markedCurve B).toAffine.negY 0 y₀ := by
      simp only [WeierstrassCurve.Affine.negY, markedCurve, zero_mul, sub_zero]
      rcases hy₀ with rfl | rfl
      · intro hh; exact hB0 (by linear_combination hh)
      · intro hh; exact hB0 (by linear_combination -hh)
    rw [WeierstrassCurve.Affine.Point.add_some (fun hh => hny hh.2),
      WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    have hsl : (markedCurve B).toAffine.slope 0 0 y₀ y₀ = 0 := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny]
      simp [markedCurve]
    rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, hsl]
    simp [markedCurve]
  have hy : y = 0 ∨ y = -B := by
    rcases mul_eq_zero.mp heq with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (eq_neg_of_add_eq_zero_left h0)
  rw [show (3 : ℕ) • (WeierstrassCurve.Affine.Point.some 0 y h) =
      (.some 0 y h + .some 0 y h) + .some 0 y h by abel,
    hadd_self h hy, neg_add_cancel]

/-- **Theorem 2.3, Step 3 (globalized over `L = F(B^{1/3})`):**
Let `F` be any number field containing `ζ` (`ζ² + ζ + 1 = 0`), let `B ∈ F^×`, and let `v` be ANY
finite place of `F` with `v(B) = 1` and `v(3) = 1`. Then from `External.FormalLogIntegrality`
ALONE, for every prime `p ≠ 3` with `v(p) = 1`, `E_B(F)` has **NO nonzero `p`-torsion**! -/
theorem no_prime_torsion_of_ramified_place (hF : FormalLogIntegrality)
    {F : Type} [Field F] [NumberField F] [DecidableEq F]
    {ζ B : F} (hz : ζ ^ 2 + ζ + 1 = 0) (hB0 : B ≠ 0)
    (v : Place F) (hvB : v.valuation F B = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)))
    (hv3 : v.valuation F (3 : F) = 1)
    {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hvp : v.valuation F (p : F) = 1)
    (P : (markedCurve B).toAffine.Point) (hP : p • P = 0) : P = 0 := by
  classical
  cases P with
  | zero => rfl
  | some x y h =>
    exfalso
    -- Step 1: `X³ - B` is irreducible over `F` because `v(B) = 1` is not divisible by `3`.
    let fB : F[X] := X ^ 3 - C B
    have hfB_deg : fB.natDegree = 3 := by unfold fB; compute_degree!
    have hfB_monic : fB.Monic := by unfold fB; monicity!
    have hfB_irr : Irreducible fB := by
      rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hfB_deg]; norm_num)
        (by rw [hfB_deg])]
      refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
      have hroot : r ^ 3 = B := by
        have := (mem_roots hfB_monic.ne_zero).mp hr
        simpa [fB, sub_eq_zero] using this
      have hr0 : r ≠ 0 := by rintro rfl; simp at hroot; exact hB0 hroot.symm
      have hvr : v.valuation F r ^ 3 = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
        rw [← map_pow, hroot, hvB]
      obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp ((v.valuation F).ne_zero_iff.mpr hr0)
      rw [← hu, ← WithZero.coe_pow, WithZero.coe_inj] at hvr
      have := congrArg Multiplicative.toAdd hvr
      simp at this
      omega
    -- Step 2: Build the degree-3 number field `L = F(B^{1/3})` and its `F`-automorphism `γ(β) = ζ β`.
    have : Fact (Irreducible fB) := ⟨hfB_irr⟩
    let L := AdjoinRoot fB
    have : Module.Finite F L := (AdjoinRoot.powerBasis hfB_monic.ne_zero).finite
    have hdegL : Module.finrank F L = 3 := by
      rw [(AdjoinRoot.powerBasis hfB_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hfB_deg]
    let : NumberField L :=
      { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
        to_finiteDimensional := Module.Finite.trans F L }
    let β : L := AdjoinRoot.root fB
    have hβ3 : β ^ 3 = algebraMap F L B := by
      have h0 := AdjoinRoot.eval₂_root fB
      rw [AdjoinRoot.algebraMap_eq]
      simpa [fB, sub_eq_zero] using h0
    have hβ0 : β ≠ 0 := by
      rintro h0; rw [h0, zero_pow (by norm_num)] at hβ3
      exact hB0 ((algebraMap F L).injective (by simpa using hβ3.symm))
    let ζL : L := algebraMap F L ζ
    have hζL : ζL ^ 2 + ζL + 1 = 0 := by
      have := congrArg (algebraMap F L) hz; simpa [ζL] using this
    have hζL3 : ζL ^ 3 = 1 := by linear_combination (ζL - 1) * hζL
    have hroot1 : aeval (ζL * β) fB = 0 := by simp [fB, mul_pow, hζL3, hβ3]
    have hroot2 : aeval (ζL ^ 2 * β) fB = 0 := by
      have hζ6 : (ζL ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζL3, one_pow]
      simp [fB, mul_pow, hζ6, hβ3]
    let γHom : L →ₐ[F] L := AdjoinRoot.liftAlgHom fB (Algebra.ofId F L) (ζL * β) hroot1
    let γInv : L →ₐ[F] L := AdjoinRoot.liftAlgHom fB (Algebra.ofId F L) (ζL ^ 2 * β) hroot2
    have hγHom_β : γHom β = ζL * β := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hγInv_β : γInv β = ζL ^ 2 * β := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hγ1 : γHom.comp γInv = AlgHom.id F L := by
      apply AdjoinRoot.algHom_ext
      change γHom (γInv β) = β
      rw [hγInv_β, map_mul, map_pow, γHom.commutes, hγHom_β, ← mul_assoc, ← pow_succ, hζL3, one_mul]
    have hγ2 : γInv.comp γHom = AlgHom.id F L := by
      apply AdjoinRoot.algHom_ext
      change γInv (γHom β) = β
      rw [hγHom_β, map_mul, γInv.commutes, hγInv_β, ← mul_assoc, ← pow_succ', hζL3, one_mul]
    let γ : L ≃ₐ[F] L := AlgEquiv.ofAlgHom γHom γInv hγ1 hγ2
    have hγβ : γ β = ζL * β := hγHom_β
    -- Step 3: Pick a finite place `w` of `L` lying over `v`; prove `e(w/v) = 3`, `f(w/v) = 1`, unique.
    have hinjO : Function.Injective (algebraMap (𝓞 F) (𝓞 L)) := by
      intro a b hab
      have hL := congrArg (algebraMap (𝓞 L) L) hab
      simp only [← IsScalarTower.algebraMap_apply] at hL
      exact Subtype.ext ((algebraMap F L).injective hL)
    have hkerO : RingHom.ker (algebraMap (𝓞 F) (𝓞 L)) ≤ v.asIdeal := by
      intro a ha
      rw [RingHom.mem_ker] at ha
      have ha0 : a = 0 := hinjO (by simpa using ha)
      rw [ha0]; exact v.asIdeal.zero_mem
    obtain ⟨M, hMmax, hMunder⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral v.asIdeal hkerO
    have hMbot : M ≠ ⊥ := by
      intro hbot
      apply v.ne_bot
      rw [← hMunder, Ideal.under, hbot]
      ext a
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      exact ⟨fun h => hinjO (by simpa using h), fun h => by rw [h, map_zero]⟩
    let w : Place L := ⟨M, hMmax.isPrime, hMbot⟩
    have hw_over : w.asIdeal.LiesOver v.asIdeal := ⟨hMunder.symm⟩
    -- Compute `e = w.asIdeal.ramificationIdx (𝓞 F)` and `f = w.asIdeal.inertiaDeg (𝓞 F)`
    have he_eq : v.asIdeal.ramificationIdx' w.asIdeal = w.asIdeal.ramificationIdx (𝓞 F) :=
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot
    have he_dvd : 3 ∣ w.asIdeal.ramificationIdx (𝓞 F) := by
      have hvalB := HeightOneSpectrum.valuation_liesOver L v w B
      rw [he_eq, hvB, ← hβ3, map_pow] at hvalB
      obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp ((w.valuation L).ne_zero_iff.mpr hβ0)
      rw [← hu, ← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at hvalB
      have := congrArg Multiplicative.toAdd hvalB
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_neg, mul_one] at this
      have h3 : (3 : ℤ) ∣ -(w.asIdeal.ramificationIdx (𝓞 F) : ℤ) :=
        ⟨Multiplicative.toAdd u, by simpa using this⟩
      exact Int.natCast_dvd_natCast.mp (dvd_neg.mp h3)
    have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos w.asIdeal (𝓞 F)
    have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
    have he_ge3 : 3 ≤ w.asIdeal.ramificationIdx (𝓞 F) := Nat.le_of_dvd he_pos he_dvd
    -- Fundamental identity `∑_{q ∣ v} e(q) f(q) = [L : F] = 3`
    let : Fintype (v.asIdeal.primesOver (𝓞 L)) := Fintype.ofFinite _
    have hfinrankO : Module.finrank (𝓞 F) (𝓞 L) = 3 := by
      rw [← hdegL]
      exact (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L).symm
    have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)
    rw [hfinrankO] at hsum
    let wElem : v.asIdeal.primesOver (𝓞 L) := ⟨w.asIdeal, w.isPrime, hw_over⟩
    have hterm_le : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) ≤ 3 := by
      rw [← hsum]
      exact Finset.single_le_sum
        (f := fun q : v.asIdeal.primesOver (𝓞 L) => q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F))
        (fun q _ => Nat.zero_le _) (Finset.mem_univ wElem)
    have he_eq3 : w.asIdeal.ramificationIdx (𝓞 F) = 3 := by nlinarith
    have hf_eq1 : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by nlinarith
    have hw_unique : ∀ q : v.asIdeal.primesOver (𝓞 L), q = wElem := by
      intro q
      by_contra hne
      have hq_pos : 1 ≤ q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) := by
        have : q.1.IsPrime := q.2.1
        exact Nat.mul_pos (Ideal.ramificationIdx_pos q.1 (𝓞 F)) (Ideal.inertiaDeg_pos q.1 (𝓞 F))
      have hpair : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) +
          q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) ≤ 3 := by
        rw [← hsum]
        have hsub : ({wElem, q} : Finset (v.asIdeal.primesOver (𝓞 L))) ⊆ Finset.univ :=
          Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun q' : v.asIdeal.primesOver (𝓞 L) =>
            q'.1.ramificationIdx (𝓞 F) * q'.1.inertiaDeg (𝓞 F))
          hsub (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_pair (Ne.symm hne)] at this
      rw [he_eq3, hf_eq1] at hpair
      omega
    -- Step 4: `γ` fixes `w` and acts trivially on `𝓞 L ⧸ w` (`w(γ u - u) < 1` for all `w(u) ≤ 1`).
    let γO : 𝓞 L ≃ₐ[𝓞 F] 𝓞 L := RingOfIntegers.mapAlgEquiv γ
    have hγO_coe : ∀ a : 𝓞 L, ((γO a : 𝓞 L) : L) = γ (a : L) := fun _ => rfl
    have hγO_comap : w.asIdeal.comap (γO : 𝓞 L →+* 𝓞 L) = w.asIdeal := by
      let qI : Ideal (𝓞 L) := w.asIdeal.comap (γO : 𝓞 L →+* 𝓞 L)
      have hqP : qI.IsPrime := Ideal.comap_isPrime (γO : 𝓞 L →+* 𝓞 L) w.asIdeal
      have hqOver : qI.LiesOver v.asIdeal := by
        refine ⟨?_⟩
        rw [Ideal.under, Ideal.comap_comap]
        have hcomp : (γO : 𝓞 L →+* 𝓞 L).comp (algebraMap (𝓞 F) (𝓞 L)) = algebraMap (𝓞 F) (𝓞 L) :=
          RingHom.ext fun c => γO.commutes c
        rw [hcomp]
        exact hMunder.symm
      exact congrArg Subtype.val (hw_unique ⟨qI, hqP, hqOver⟩)
    have hγ_int_sub : ∀ a : 𝓞 L, γO a - a ∈ w.asIdeal := by
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : w.asIdeal.IsMaximal := w.isMaximal
      have hfin1 : Module.finrank (𝓞 F ⧸ v.asIdeal) (𝓞 L ⧸ w.asIdeal) = 1 := by
        rw [← Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal, hf_eq1]
      let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
      let : Field (𝓞 L ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      let iMap : (𝓞 F ⧸ v.asIdeal) →ₗ[𝓞 F ⧸ v.asIdeal] (𝓞 L ⧸ w.asIdeal) :=
        Algebra.linearMap (𝓞 F ⧸ v.asIdeal) (𝓞 L ⧸ w.asIdeal)
      have hiInj : Function.Injective iMap := (algebraMap (𝓞 F ⧸ v.asIdeal) (𝓞 L ⧸ w.asIdeal)).injective
      have : FiniteDimensional (𝓞 F ⧸ v.asIdeal) (𝓞 L ⧸ w.asIdeal) :=
        Module.finite_of_finrank_pos (by omega)
      have hiSurj : Function.Surjective iMap :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [Module.finrank_self, hfin1])).mp hiInj
      intro a
      obtain ⟨cQ, hcQ⟩ := hiSurj (Ideal.Quotient.mk w.asIdeal a)
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective cQ
      have hdiff : a - algebraMap (𝓞 F) (𝓞 L) c ∈ w.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have heq : Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 F) (𝓞 L) c) =
            Ideal.Quotient.mk w.asIdeal a := hcQ
        rw [heq, sub_self]
      have hγdiff : γO a - algebraMap (𝓞 F) (𝓞 L) c ∈ w.asIdeal := by
        have hmem : γO (a - algebraMap (𝓞 F) (𝓞 L) c) ∈ w.asIdeal := by
          have : a - algebraMap (𝓞 F) (𝓞 L) c ∈ w.asIdeal.comap (γO : 𝓞 L →+* 𝓞 L) := by
            rw [hγO_comap]; exact hdiff
          exact this
        rw [map_sub, γO.commutes] at hmem
        exact hmem
      have : γO a - a = (γO a - algebraMap (𝓞 F) (𝓞 L) c) - (a - algebraMap (𝓞 F) (𝓞 L) c) := by ring
      rw [this]
      exact w.asIdeal.sub_mem hγdiff hdiff
    have hγ_sub_lt : ∀ u : L, w.valuation L u ≤ 1 → w.valuation L (γ u - u) < 1 := by
      intro u hu
      obtain ⟨a, d, had⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w u hu
      have hd_not : (d : 𝓞 L) ∉ w.asIdeal := d.prop
      have hγd_not : γO (d : 𝓞 L) ∉ w.asIdeal := by
        intro hmem
        have hmem' : (d : 𝓞 L) ∈ w.asIdeal.comap (γO : 𝓞 L →+* 𝓞 L) := hmem
        rw [hγO_comap] at hmem'
        exact hd_not hmem'
      have hdL : ((d : 𝓞 L) : L) ≠ 0 := by
        intro h0; apply hd_not
        have : (d : 𝓞 L) = 0 := by exact_mod_cast h0
        rw [this]; exact w.asIdeal.zero_mem
      have hγdL : (γO (d : 𝓞 L) : L) ≠ 0 := by
        intro h0; apply hγd_not
        have : γO (d : 𝓞 L) = 0 := by exact_mod_cast h0
        rw [this]; exact w.asIdeal.zero_mem
      have hu_eq : u = (a : L) / ((d : 𝓞 L) : L) := eq_div_of_mul_eq hdL had
      have hγu_eq : γ u = (γO a : L) / (γO (d : 𝓞 L) : L) := by
        rw [hu_eq, map_div₀, hγO_coe, hγO_coe]
      have hsub_eq : γ u - u =
          (((γO a - a) * (d : 𝓞 L) - a * (γO (d : 𝓞 L) - (d : 𝓞 L)) : 𝓞 L) : L) /
            ((γO (d : 𝓞 L) * (d : 𝓞 L) : 𝓞 L) : L) := by
        rw [hγu_eq, hu_eq, div_sub_div _ _ hγdL hdL]
        push_cast
        ring
      rw [hsub_eq, map_div₀]
      have hden : w.valuation L ((γO (d : 𝓞 L) * (d : 𝓞 L) : 𝓞 L) : L) = 1 := by
        push_cast
        rw [map_mul, valuation_eq_one_of_not_mem w hγd_not, valuation_eq_one_of_not_mem w hd_not,
          mul_one]
      rw [hden, div_one, show (((γO a - a) * (d : 𝓞 L) - a * (γO (d : 𝓞 L) - (d : 𝓞 L)) : 𝓞 L) : L) =
          algebraMap (𝓞 L) L _ from rfl, HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact w.asIdeal.sub_mem (Ideal.mul_mem_right _ _ (hγ_int_sub a))
        (Ideal.mul_mem_left _ _ (hγ_int_sub d))
    -- Step 5: Map `P = (x, y) ∈ E_B(F)` into `E_1(L)` via `ψ(x, y) = (β⁻² x, β⁻³ y)` and apply `torsion_dichotomy_general`!
    have hscal_eq : (β⁻¹ ^ 3) * algebraMap F L B = 1 := by
      rw [← hβ3, inv_pow, inv_mul_cancel₀ (pow_ne_zero 3 hβ0)]
    let ψ : (markedCurve B).toAffine.Point →+ (markedCurve (1 : L)).toAffine.Point :=
      (hscal_eq ▸ (scale (algebraMap F L B) (β⁻¹ ^ 2) (β⁻¹ ^ 3)
        (pow_ne_zero 2 (inv_ne_zero hβ0)) (pow_ne_zero 3 (inv_ne_zero hβ0))
        (by rw [← pow_mul, ← pow_mul])) : (markedCurve (algebraMap F L B)).toAffine.Point →+
          (markedCurve (1 : L)).toAffine.Point).comp (mapPoint (algebraMap F L) B)
    have hψ_some : ∀ (x₀ y₀ : F) (h₀ : (markedCurve B).toAffine.Nonsingular x₀ y₀),
        ∃ (h₁ : (markedCurve (1 : L)).toAffine.Nonsingular (β⁻¹ ^ 2 * algebraMap F L x₀)
          (β⁻¹ ^ 3 * algebraMap F L y₀)),
          ψ (.some x₀ y₀ h₀) = .some (β⁻¹ ^ 2 * algebraMap F L x₀) (β⁻¹ ^ 3 * algebraMap F L y₀) h₁ := by
      intro x₀ y₀ h₀
      have hgen : ∀ (C : L) (hC : β⁻¹ ^ 3 * algebraMap F L B = C),
          ∃ (h₁ : (markedCurve C).toAffine.Nonsingular (β⁻¹ ^ 2 * algebraMap F L x₀)
            (β⁻¹ ^ 3 * algebraMap F L y₀)),
            (hC ▸ scale (algebraMap F L B) (β⁻¹ ^ 2) (β⁻¹ ^ 3)
              (pow_ne_zero 2 (inv_ne_zero hβ0)) (pow_ne_zero 3 (inv_ne_zero hβ0))
              (by rw [← pow_mul, ← pow_mul]) : (markedCurve (algebraMap F L B)).toAffine.Point →+
                (markedCurve C).toAffine.Point)
              (mapPoint (algebraMap F L) B (.some x₀ y₀ h₀)) =
            .some (β⁻¹ ^ 2 * algebraMap F L x₀) (β⁻¹ ^ 3 * algebraMap F L y₀) h₁ := by
        intro C hC
        subst hC
        exact ⟨_, rfl⟩
      exact hgen 1 hscal_eq
    obtain ⟨h₁, hψP⟩ := hψ_some x y h
    set u : L := β⁻¹ ^ 2 * algebraMap F L x
    have hpψ : (p : ℤ) • (WeierstrassCurve.Affine.Point.some u (β⁻¹ ^ 3 * algebraMap F L y) h₁ :
        (markedCurve (1 : L)).toAffine.Point) = 0 := by
      rw [← hψP, natCast_zsmul, ← map_nsmul, hP, map_zero]
    have hw1 : w.valuation L (1 : L) = 1 := map_one _
    have hw3 : w.valuation L (3 : L) = 1 := by
      have := HeightOneSpectrum.valuation_liesOver L v w (3 : F)
      rw [hv3, one_pow, map_ofNat] at this
      exact this.symm
    have hwp : w.valuation L ((p : ℤ) : L) = 1 := by
      have := HeightOneSpectrum.valuation_liesOver L v w (p : F)
      rw [hvp, one_pow, map_natCast] at this
      simpa using this.symm
    rcases torsion_dichotomy_general hF hζL w hw1 hw3 h₁ (p : ℤ) hwp hpψ with hu0 | hwu1
    · -- `u = 0` forces `x = 0`, so `3 • P = 0`, contradicting `p • P = 0` and `p ≠ 3` prime!
      have hx0 : x = 0 := by
        have hax0 : algebraMap F L x = 0 :=
          (mul_eq_zero.mp hu0).resolve_left (pow_ne_zero 2 (inv_ne_zero hβ0))
        exact (algebraMap F L).injective (by simpa using hax0)
      subst hx0
      have h3P : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some 0 y h : (markedCurve B).toAffine.Point) = 0 :=
        three_smul_eq_zero_of_x_eq_zero h
      have hdvd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hP) (addOrderOf_dvd_of_nsmul_eq_zero h3P)
      rw [(Nat.coprime_primes hp Nat.prime_three).mpr hp3] at hdvd
      exact WeierstrassCurve.Affine.Point.some_ne_zero h
        (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))
    · -- `w(u) = 1`: `γ u = ζL * u` gives `w(γ u - u) = w(ζL - 1) * w(u) = 1`, contradicting `w(γ u - u) < 1`!
      have hlt : w.valuation L (γ u - u) < 1 := hγ_sub_lt u hwu1.le
      have hγu : γ u = ζL * u := by
        simp only [u, map_mul, map_pow, map_inv₀, hγβ, γ.commutes, mul_inv, mul_pow]
        have hinv2 : ζL⁻¹ ^ 2 = ζL := by
          have hζ0 : ζL ≠ 0 := by rintro h0; rw [h0] at hζL; simp at hζL
          rw [inv_pow, eq_comm]
          exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ', hζL3])
        rw [hinv2]
        ring
      have hval_eq : w.valuation L (γ u - u) = 1 := by
        rw [hγu, show ζL * u - u = -(1 - ζL) * u by ring, map_mul, Valuation.map_neg,
          valuation_one_sub_zeta' hζL w hw3, hwu1, mul_one]
      rw [hval_eq] at hlt
      exact lt_irrefl 1 hlt

/-- **Two-place unconditional elimination of `PrimeToThreeTorsionFree`:**
If `E_B(F)` has TWO finite places `v₁, v₂ ∤ 3` with `v_i(B) = 1` such that every rational prime
is a unit at `v₁` or at `v₂` (for instance, `v₁` and `v₂` lie above distinct rational primes),
then `E_B(F)` has **NO nonzero `p`-torsion for ANY prime `p ≠ 3`**, from `FormalLogIntegrality`
alone! -/
theorem primeToThreeTorsionFree_of_two_ramified_places (hF : FormalLogIntegrality)
    {K' : TotallyRealField} (E : MarkedCarrier K') [CharZero E.F] [NumberField E.F]
    (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    (v₁ v₂ : Place E.F)
    (hB₁ : v₁.valuation E.F E.B = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)))
    (hB₂ : v₂.valuation E.F E.B = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)))
    (h3₁ : v₁.valuation E.F (3 : E.F) = 1)
    (h3₂ : v₂.valuation E.F (3 : E.F) = 1)
    (hsep : ∀ p : ℕ, p.Prime → v₁.valuation E.F (p : E.F) = 1 ∨ v₂.valuation E.F (p : E.F) = 1) :
    ∀ p : ℕ, p.Prime → p ≠ 3 → ∀ P : E.points, p • P = 0 → P = 0 := by
  classical
  intro p hp hp3 P hP
  rcases hsep p hp with hv1 | hv2
  · exact no_prime_torsion_of_ramified_place hF hz E.B_ne_zero v₁ hB₁ h3₁ hp hp3 hv1 P hP
  · exact no_prime_torsion_of_ramified_place hF hz E.B_ne_zero v₂ hB₂ h3₂ hp hp3 hv2 P hP

/-- Helper: two principal prime ideals `(m₁)` and `(n₁)` of DISTINCT prime norms `N(m₁) ≠ N(n₁)`
separate every rational prime `p` (at least one of them has `v(p) = 1`). -/
theorem distinct_prime_norm_separates {F : Type} [Field F] [NumberField F]
    {m₁ n₁ : 𝓞 F} (hm : (Ideal.absNorm (Ideal.span {m₁})).Prime)
    (hn : (Ideal.absNorm (Ideal.span {n₁})).Prime)
    (hne : Ideal.absNorm (Ideal.span {m₁}) ≠ Ideal.absNorm (Ideal.span {n₁})) :
    ∀ p : ℕ, p.Prime →
      (placeOf m₁ hm).valuation F (p : F) = 1 ∨ (placeOf n₁ hn).valuation F (p : F) = 1 := by
  intro p hp
  have hnot : ∀ {z : 𝓞 F} (hz : (Ideal.absNorm (Ideal.span {z})).Prime),
      p ≠ Ideal.absNorm (Ideal.span {z}) → (placeOf z hz).valuation F (p : F) = 1 := by
    intro z hz hpz
    rw [show (p : F) = ((p : 𝓞 F) : F) by simp]
    apply valuation_eq_one_of_not_mem (placeOf z hz)
    intro hmem
    have hdvd : Ideal.absNorm (Ideal.span {z}) ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    rw [Ideal.absNorm_span_natCast] at hdvd
    have hpdvd : Ideal.absNorm (Ideal.span {z}) ∣ p := hz.dvd_of_dvd_pow hdvd
    exact hpz ((Nat.prime_dvd_prime_iff_eq hz hp).mp hpdvd).symm
  by_cases hpm : p = Ideal.absNorm (Ideal.span {m₁})
  · exact Or.inr (hnot hn (by omega))
  · exact Or.inl (hnot hm hpm)

/-- **UNCONDITIONAL `PrimeToThreeTorsionFree` (and `PrimeToSixTorsionFree`) on `carrierProp22`**
from `External.FormalLogIntegrality` ALONE! Uses the two terminal places `(m₁)` and `(n₁)`. -/
theorem primeToThreeTorsionFree_prop22 (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (s : ℕ) [Fact (¬ IsSquare (s : K))] (X : ExternalInputs)
    (D : Prop22Datum K s X.classical.kummerMap) {tStar : ℕ} {m₁ n₁ l₁ : 𝓞 (FF K s)}
    (hT : Prop22TerminalTripleSpec D.pStar (54 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs) tStar D.a D.ρ m₁ n₁ l₁)
    (hB : ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0) :
    ∀ p : ℕ, p.Prime → p ≠ 3 →
      ∀ P : (carrierProp22 K s D m₁ n₁ l₁ hB).points, p • P = 0 → P = 0 := by
  set C := 54 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs
  set wm := placeOf m₁ hT.prime_m
  set wn := placeOf n₁ hT.prime_n
  have h3C : 3 ∣ C := ⟨18 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs, by simp only [C]; ring⟩
  have hBm : wm.valuation (FF K s) ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) =
      WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
    have hρm : wm.valuation (FF K s) (D.ρ : FF K s) = 1 :=
      valuation_eq_one_of_not_mem wm hT.rho_unit.1
    have hmm : wm.valuation (FF K s) (m₁ : FF K s) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
      valuation_placeOf_self m₁ hT.prime_m
    have hnm : wm.valuation (FF K s) (n₁ : FF K s) = 1 :=
      valuation_eq_one_of_not_mem wm (not_mem_span_of_ne hT.prime_m hT.prime_n hT.ne_mn)
    have hlm : wm.valuation (FF K s) (l₁ : FF K s) = 1 :=
      valuation_eq_one_of_not_mem wm (not_mem_span_of_ne hT.prime_m hT.prime_l hT.ne_ml)
    push_cast; simp only [map_mul, hρm, hmm, hnm, hlm, one_mul, mul_one]
  have hBn : wn.valuation (FF K s) ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) =
      WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
    have hρn : wn.valuation (FF K s) (D.ρ : FF K s) = 1 :=
      valuation_eq_one_of_not_mem wn hT.rho_unit.2.1
    have hmn : wn.valuation (FF K s) (m₁ : FF K s) = 1 :=
      valuation_eq_one_of_not_mem wn (not_mem_span_of_ne hT.prime_n hT.prime_m hT.ne_mn.symm)
    have hnn : wn.valuation (FF K s) (n₁ : FF K s) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
      valuation_placeOf_self n₁ hT.prime_n
    have hln : wn.valuation (FF K s) (l₁ : FF K s) = 1 :=
      valuation_eq_one_of_not_mem wn (not_mem_span_of_ne hT.prime_n hT.prime_l hT.ne_nl)
    push_cast; simp only [map_mul, hρn, hmn, hnn, hln, one_mul, mul_one]
  have h3_of_cop : ∀ {z : 𝓞 (FF K s)} (hz : (Ideal.absNorm (Ideal.span {z})).Prime),
      IsCoprime z (C : 𝓞 (FF K s)) → (placeOf z hz).valuation (FF K s) (3 : FF K s) = 1 := by
    intro z hz ⟨a, b, hab⟩
    rw [show (3 : FF K s) = ((3 : 𝓞 (FF K s)) : FF K s) from (map_ofNat (algebraMap _ _) 3).symm]
    apply valuation_eq_one_of_not_mem (placeOf z hz)
    intro h3mem
    have hCmem : (C : 𝓞 (FF K s)) ∈ (placeOf z hz).asIdeal := by
      obtain ⟨d, hd⟩ := h3C
      rw [hd]; push_cast; exact Ideal.mul_mem_right _ _ h3mem
    apply (placeOf z hz).isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    exact (placeOf z hz).asIdeal.add_mem
      (Ideal.mul_mem_left _ a (Ideal.mem_span_singleton_self z))
      (Ideal.mul_mem_left _ b hCmem)
  exact primeToThreeTorsionFree_of_two_ramified_places X.classical.formalLog
    (carrierProp22 K s D m₁ n₁ l₁ hB) (zeta_eq K s) wm wn hBm hBn
    (h3_of_cop hT.prime_m hT.coprime_C_m) (h3_of_cop hT.prime_n hT.coprime_C_n)
    (distinct_prime_norm_separates hT.prime_m hT.prime_n hT.norm_ne_mn)

/-- **UNCONDITIONAL `PrimeToThreeTorsionFree` (and `PrimeToSixTorsionFree`) ALSO on the Wave 3
Step 1 carrier `carrierOf`** from `External.FormalLogIntegrality` ALONE!
(Uses `(n₁)` and `a ∣ p_*`, where `p_* ≠ 3` and `n₁` is coprime to `C` so `N(n₁) ≠ p_*`!) -/
theorem primeToThreeTorsionFree_wave3_carrierOf
    (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (s : ℕ) [Fact (¬ IsSquare (s : K))] (X : ExternalInputs)
    {pStar : ℕ} (hp : pStar.Prime) (hp3 : pStar ≠ 3)
    {C k : ℕ} {ρ m₁ n₁ l₁ : 𝓞 (FF K s)} (h3C : 3 ∣ C) (hpC : pStar ∣ C)
    (hT : TerminalTripleSpec pStar C k ρ m₁ n₁ l₁)
    (hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (hMark : MarkAt pStar ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s)) :
    ∀ p : ℕ, p.Prime → p ≠ 3 →
      ∀ P : (carrierOf K s _ hB pStar hp).points, p • P = 0 → P = 0 := by
  obtain ⟨a, ha, hBa, -⟩ := hMark
  set wn := placeOf n₁ hT.prime_n
  have hBn : wn.valuation (FF K s) ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) =
      WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
    have hρn : wn.valuation (FF K s) (ρ : FF K s) = 1 :=
      valuation_eq_one_of_not_mem wn hT.rho_unit.2.1
    have hmn : wn.valuation (FF K s) (m₁ : FF K s) = 1 :=
      valuation_eq_one_of_not_mem wn (not_mem_span_of_ne hT.prime_n hT.prime_m hT.ne_mn.symm)
    have hnn : wn.valuation (FF K s) (n₁ : FF K s) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
      valuation_placeOf_self n₁ hT.prime_n
    have hln : wn.valuation (FF K s) (l₁ : FF K s) = 1 :=
      valuation_eq_one_of_not_mem wn (not_mem_span_of_ne hT.prime_n hT.prime_l hT.ne_nl)
    push_cast; simp only [map_mul, hρn, hmn, hnn, hln, one_mul, mul_one]
  have h3a : a.valuation (FF K s) (3 : FF K s) = 1 := by
    rw [show (3 : FF K s) = ((3 : 𝓞 (FF K s)) : FF K s) from (map_ofNat (algebraMap _ _) 3).symm]
    apply valuation_eq_one_of_not_mem a
    intro h3mem
    have hcop : Nat.Coprime 3 pStar := (Nat.coprime_primes Nat.prime_three hp).mpr hp3.symm
    obtain ⟨r, t, hrt⟩ := (Nat.isCoprime_iff_coprime.mpr hcop).map (Int.castRingHom (𝓞 (FF K s)))
    apply a.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (1 : 𝓞 (FF K s)) = r * 3 + t * ((pStar : ℤ) : 𝓞 (FF K s)) := by simpa using hrt.symm
    rw [this]
    exact a.asIdeal.add_mem (Ideal.mul_mem_left _ _ h3mem) (Ideal.mul_mem_left _ _ ha)
  have h3n : wn.valuation (FF K s) (3 : FF K s) = 1 := by
    rw [show (3 : FF K s) = ((3 : 𝓞 (FF K s)) : FF K s) from (map_ofNat (algebraMap _ _) 3).symm]
    apply valuation_eq_one_of_not_mem wn
    intro h3mem
    have hCmem : (C : 𝓞 (FF K s)) ∈ wn.asIdeal := by
      obtain ⟨d, hd⟩ := h3C
      rw [hd]; push_cast; exact Ideal.mul_mem_right _ _ h3mem
    exact not_mem_of_unit_residue (span_isMaximal_of_prime_norm hT.prime_n).ne_top hCmem hT.res_n
      isCoprime_one_left (Ideal.mem_span_singleton_self n₁)
  have hsep : ∀ p : ℕ, p.Prime →
      a.valuation (FF K s) (p : FF K s) = 1 ∨ wn.valuation (FF K s) (p : FF K s) = 1 := by
    intro p hpp
    by_cases hppStar : p = pStar
    · right
      subst hppStar
      rw [show (p : FF K s) = ((p : 𝓞 (FF K s)) : FF K s) by simp]
      apply valuation_eq_one_of_not_mem wn
      intro hp_mem
      have hCmem : (C : 𝓞 (FF K s)) ∈ wn.asIdeal := by
        obtain ⟨d, hd⟩ := hpC
        rw [hd]; push_cast; exact Ideal.mul_mem_right _ _ hp_mem
      exact not_mem_of_unit_residue (span_isMaximal_of_prime_norm hT.prime_n).ne_top hCmem hT.res_n
        isCoprime_one_left (Ideal.mem_span_singleton_self n₁)
    · left
      rw [show (p : FF K s) = ((p : 𝓞 (FF K s)) : FF K s) by simp]
      apply valuation_eq_one_of_not_mem a
      intro hpmem
      have hcop : Nat.Coprime p pStar := (Nat.coprime_primes hpp hp).mpr hppStar
      obtain ⟨r, t, hrt⟩ := (Nat.isCoprime_iff_coprime.mpr hcop).map (Int.castRingHom (𝓞 (FF K s)))
      apply a.isPrime.ne_top
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 (FF K s)) = r * (p : 𝓞 (FF K s)) + t * ((pStar : ℤ) : 𝓞 (FF K s)) := by
        simpa using hrt.symm
      rw [this]
      exact a.asIdeal.add_mem (Ideal.mul_mem_left _ _ hpmem) (Ideal.mul_mem_left _ _ ha)
  exact primeToThreeTorsionFree_of_two_ramified_places X.classical.formalLog
    (carrierOf K s _ hB pStar hp) (zeta_eq K s) a wn hBa hBn h3a h3n hsep

end RamifiedCubicStep3

end UnconditionalTorsion

/-! ## Section 5: Complete `ConcreteCMRankOne`, `ResidualClassicalGlue`, and `Theorem1_1_Statement`
on `carrierProp22` with ZERO torsion residual hypothesis! -/

section FinalProp22Assembly

open Wave3_SquaringAndRecognition Wave4_FinalAssembly

/-! ### Self-contained `ℤ[ζ₃]`-module passage (`finrank = 2` + `3`-killed torsion `→ ConcreteCMRankOne`) -/

private theorem cm_sq_eq' {L : Type*} [AddCommGroup L] (c : L →+ L)
    (hc : ∀ x, c (c x) + c x + x = 0) (x : L) : c (c x) = -(c x) - x :=
  calc c (c x) = (c (c x) + c x + x) - c x - x := by abel
    _ = -(c x) - x := by rw [hc x]; abel

private theorem eisenstein_coords_eq_zero' {L : Type*} [AddCommGroup L] (c : L →+ L)
    (hc : ∀ x, c (c x) + c x + x = 0) {P : L}
    (hP : ∀ n : ℤ, n • P = 0 → n = 0) {a b : ℤ} (h : a • P + b • c P = 0) :
    a = 0 ∧ b = 0 := by
  have hcc := cm_sq_eq' c hc P
  have key : (a ^ 2 - a * b + b ^ 2) • P =
      (a - b) • (a • P + b • c P) - b • c (a • P + b • c P) := by
    simp only [map_add, map_zsmul, hcc]; module
  rw [h, map_zero, smul_zero, smul_zero, sub_zero] at key
  have h0 := hP _ key
  have hb : b = 0 := by
    have : b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    exact (pow_eq_zero_iff two_ne_zero).mp this
  subst hb
  have ha : a ^ 2 = 0 := by nlinarith
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp ha, rfl⟩

private theorem exists_eisenstein_generator' {L : Type*} [AddCommGroup L]
    [Module.Finite ℤ L] [Module.IsTorsionFree ℤ L]
    (c : L →+ L) (hc : ∀ x, c (c x) + c x + x = 0) (hrank : Module.finrank ℤ L = 2) :
    ∃ P : L, ∀ x : L, ∃ a b : ℤ, x = a • P + b • c P := by
  classical
  let K3 := CyclotomicField 3 ℚ
  have _ : IsCyclotomicExtension {3} ℚ K3 := CyclotomicField.isCyclotomicExtension 3 ℚ
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K3) 3 :=
    IsCyclotomicExtension.zeta_spec 3 ℚ K3
  have _ : IsPrincipalIdealRing (𝓞 K3) := IsCyclotomicExtension.Rat.three_pid K3
  obtain ⟨pb, hgen, hdim⟩ : ∃ pb : PowerBasis ℤ (𝓞 K3), pb.gen = hζ.toInteger ∧ pb.dim = 2 :=
    ⟨hζ.integralPowerBasis, hζ.integralPowerBasis_gen, by
      rw [hζ.integralPowerBasis_dim, Nat.totient_prime Nat.prime_three]⟩
  have hmin : minpoly ℤ pb.gen = X ^ 2 + X + 1 := by
    rw [hgen, ← cyclotomic_three, cyclotomic_eq_minpoly hζ (by norm_num)]
    exact (minpoly.algebraMap_eq (IsFractionRing.injective (𝓞 K3) K3) hζ.toInteger).symm
  let cL : Module.End ℤ L := c.toIntLinearMap
  have hcL : aeval cL (minpoly ℤ pb.gen) = 0 := by
    have h1 : aeval cL (X ^ 2 + X + 1 : ℤ[X]) = cL ^ 2 + cL + 1 := by simp
    rw [hmin, h1]
    ext x
    simpa [pow_two, cL] using hc x
  let f : 𝓞 K3 →ₐ[ℤ] Module.End ℤ L := pb.lift cL hcL
  have hfη : f pb.gen = cL := pb.lift_gen cL hcL
  let _ : Module (𝓞 K3) L := Module.compHom L (f : 𝓞 K3 →+* Module.End ℤ L)
  have hsmul : ∀ (r : 𝓞 K3) (x : L), r • x = f r x := fun _ _ => rfl
  have hint : ∀ (n : ℤ) (x : L), (n : 𝓞 K3) • x = n • x := fun n x =>
    Int.cast_smul_eq_zsmul (𝓞 K3) n x
  have _ : Module.IsTorsionFree (𝓞 K3) L := Module.IsTorsionFree.of_smul_eq_zero fun r x hrx => by
    by_contra! h
    obtain ⟨hr, hx⟩ := h
    have hmem : ((Ideal.absNorm (Ideal.span {r}) : ℕ) : 𝓞 K3) ∈ Ideal.span {r} :=
      Ideal.absNorm_mem _
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
    have hn : Ideal.absNorm (Ideal.span {r}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hr
    have h0 : (Ideal.absNorm (Ideal.span {r}) : ℤ) • x = 0 := by
      rw [← hint, Int.cast_natCast, ← ht, mul_smul, hrx, smul_zero]
    exact hx ((smul_eq_zero_iff_right (by exact_mod_cast hn)).mp h0)
  have _ : Module.Finite (𝓞 K3) L := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K3) L
  have _ : Module.Free (𝓞 K3) L := inferInstance
  have h2 : Module.finrank ℤ (𝓞 K3) = 2 := by rw [pb.finrank, hdim]
  have h1 : Module.finrank (𝓞 K3) L = 1 := by
    have := Module.finrank_mul_finrank ℤ (𝓞 K3) L
    rw [h2, hrank] at this; omega
  let bas : Module.Basis Unit (𝓞 K3) L := Module.basisUnique Unit h1
  have hη : pb.gen • bas () = c (bas ()) := by rw [hsmul, hfη]; rfl
  refine ⟨bas (), fun x => ?_⟩
  have hx : x = bas.repr x () • bas () := by simpa using (bas.sum_repr x).symm
  obtain ⟨g, hgdeg, hg⟩ := pb.exists_eq_aeval (bas.repr x ())
  rw [hdim] at hgdeg
  obtain ⟨b', a', hga⟩ := exists_eq_X_add_C_of_natDegree_le_one (by omega : g.natDegree ≤ 1)
  refine ⟨a', b', ?_⟩
  calc x = bas.repr x () • bas () := hx
    _ = ((b' : 𝓞 K3) * pb.gen + (a' : 𝓞 K3)) • bas () := by rw [hg, hga]; simp
    _ = a' • bas () + b' • c (bas ()) := by rw [add_smul, mul_smul, hη, hint, hint, add_comm]

private theorem exists_cmBasis_three_smul' {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    (c : G →+ G) (hc : ∀ x, c (c x) + c x + x = 0) (hrank : Module.finrank ℤ G = 2)
    (htors : ∀ x : G, IsOfFinAddOrder x → (3 : ℕ) • x = 0) :
    ∃ P : G, P ≠ 0 ∧ Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • c P) ∧
      ∀ S : G, (∃ T : G, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • c P = S := by
  let Λ : AddSubgroup G := (nsmulAddMonoidHom (α := G) 3).range
  have hnt : ∀ x ∈ Λ, ∀ n : ℤ, n • x = 0 → n = 0 ∨ x = 0 := by
    rintro x ⟨T, rfl⟩ n hn
    by_cases h0 : n = 0
    · exact Or.inl h0
    · right
      apply htors
      rw [isOfFinAddOrder_iff_nsmul_eq_zero]
      refine ⟨n.natAbs * 3, Nat.mul_pos (Int.natAbs_pos.mpr h0) (by norm_num), ?_⟩
      rw [mul_nsmul']
      exact natAbs_nsmul_eq_zero.mpr hn
  have _ : Module.IsTorsionFree ℤ Λ := Module.IsTorsionFree.of_smul_eq_zero fun n x hx =>
    (hnt x.1 x.2 n (by simpa using congrArg Subtype.val hx)).imp id Subtype.ext
  let f : G →ₗ[ℤ] Λ := (nsmulAddMonoidHom (α := G) 3).rangeRestrict.toIntLinearMap
  have hf : Function.Surjective f := AddMonoidHom.rangeRestrict_surjective _
  have _ : Module.Finite ℤ Λ := Module.Finite.of_surjective f hf
  have hrankΛ : Module.finrank ℤ Λ = 2 := by
    have hker : LinearMap.ker f ≤ Submodule.torsion ℤ G := by
      intro x hx
      rw [Submodule.mem_torsion_iff]
      refine ⟨⟨3, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩, ?_⟩
      have h3 : (3 : ℕ) • x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      change (3 : ℤ) • x = 0
      exact_mod_cast h3
    rw [← (f.quotKerEquivOfSurjective hf).finrank_eq, finrank_quotient_eq_of_le_torsion hker, hrank]
  let cΛ : Λ →+ Λ := (c.comp Λ.subtype).codRestrict Λ (fun x => by
    obtain ⟨T, hT⟩ := x.2
    exact ⟨c T, by rw [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply, ← hT]; simp⟩)
  have hcΛ : ∀ x : Λ, cΛ (cΛ x) + cΛ x + x = 0 := fun x => Subtype.ext (hc x.1)
  obtain ⟨P₀, hgen⟩ := exists_eisenstein_generator' cΛ hcΛ hrankΛ
  have hP0 : P₀ ≠ 0 := by
    rintro rfl
    have h0 : ∀ x : Λ, x = 0 := fun x => by obtain ⟨a, b, h⟩ := hgen x; simpa using h
    have : Subsingleton Λ := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    rw [Module.finrank_zero_of_subsingleton] at hrankΛ; omega
  have hPnt : ∀ n : ℤ, n • P₀.1 = 0 → n = 0 := fun n hn =>
    (hnt _ P₀.2 n hn).resolve_right (fun h => hP0 (Subtype.ext h))
  refine ⟨P₀.1, fun h => hP0 (Subtype.ext h), ?_, fun S => ⟨fun hS => ?_, ?_⟩⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h' : (a - a') • P₀.1 + (b - b') • c P₀.1 = 0 := by
      have h'' : a • P₀.1 + b • c P₀.1 = a' • P₀.1 + b' • c P₀.1 := h
      rw [sub_smul, sub_smul]
      rw [← sub_eq_zero] at h''
      rw [← h'']; abel
    obtain ⟨h1, h2⟩ := eisenstein_coords_eq_zero' c hc hPnt h'
    exact Prod.ext (by simpa using sub_eq_zero.mp h1) (by simpa using sub_eq_zero.mp h2)
  · obtain ⟨a, b, h⟩ := hgen ⟨S, hS⟩
    exact ⟨(a, b), (congrArg Subtype.val h).symm⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact Λ.add_mem (Λ.zsmul_mem P₀.2 a) (Λ.zsmul_mem (cΛ P₀).2 b)

private theorem three_smul_eq_zero_of_isOfFinAddOrder' {G : Type*} [AddCommGroup G] (c : G →+ G)
    (hc : ∀ x, c (c x) + c x + x = 0)
    (hker : ∀ x y : G, x = y - c y → x - c x = 0 → x = 0)
    (hp : ∀ p : ℕ, p.Prime → p ≠ 3 → ∀ x : G, p • x = 0 → x = 0) :
    ∀ x : G, IsOfFinAddOrder x → (3 : ℕ) • x = 0 := by
  have hfix : ∀ x : G, x - c x = 0 → (3 : ℕ) • x = 0 := by
    intro x h
    have e : c x = x := (sub_eq_zero.mp h).symm
    have h3 := hc x; rw [e, e] at h3
    calc (3 : ℕ) • x = x + x + x := by abel
      _ = 0 := h3
  have hphi2 : ∀ x : G, (x - c x) - c (x - c x) = -(c ((3 : ℕ) • x)) := by
    intro x; rw [map_sub, map_nsmul, cm_sq_eq' c hc x]; abel
  have hpow : ∀ (k : ℕ) (x : G), (3 ^ k : ℕ) • x = 0 → x - c x = 0 := by
    intro k; induction k with
    | zero => intro x hx; rw [pow_zero, one_nsmul] at hx; rw [hx, map_zero, sub_zero]
    | succ k ih =>
      intro x hx
      have hy : (3 ^ k : ℕ) • ((x - c x) - c (x - c x)) = 0 := by
        rw [hphi2, smul_neg, ← map_nsmul, ← mul_nsmul, ← pow_succ', hx, map_zero, neg_zero]
      exact hker _ x rfl (hker _ (x - c x) rfl (ih _ hy))
  have hcop : ∀ m : ℕ, ¬ 3 ∣ m → ∀ y : G, m • y = 0 → y = 0 := by
    intro m
    refine Nat.recOnMul (motive := fun m => ¬ 3 ∣ m → ∀ y : G, m • y = 0 → y = 0) ?_ ?_ ?_ ?_ m
    · intro h; exact absurd (dvd_zero 3) h
    · intro _ y hy; simpa using hy
    · intro p hpp h3 y hy; exact hp p hpp (fun h => h3 (h ▸ dvd_rfl)) y hy
    · intro a b iha ihb hab y hy
      rw [mul_nsmul] at hy
      exact iha (fun h => hab (h.mul_right b)) y (ihb (fun h => hab (h.mul_left a)) _ hy)
  intro x hx
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by norm_num)
  rw [mul_nsmul] at hnx
  exact hfix x (hpow k x (hcop m hm _ hnx))

variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (s : ℕ)
  [Fact (¬ IsSquare (s : K))]

/-- **Theorem 2.3 (`ConcreteCMRankOne`) on `carrierProp22`, with ZERO torsion hypothesis!**
Derives `ConcreteCMRankOne` directly from `ExternalInputs`, `Prop22Datum`, and `SelmerUpperBound`
(which in turn is supplied by `selmerUpperBound_prop22` with `r₀ ≥ 1` proved automatically!). -/
theorem cmRankOne_prop22_of_selmer (X : ExternalInputs) (D : Prop22Datum K s X.classical.kummerMap)
    {tStar : ℕ} {m₁ n₁ l₁ : 𝓞 (FF K s)}
    (hT : Prop22TerminalTripleSpec D.pStar (54 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs) tStar D.a D.ρ m₁ n₁ l₁)
    (hB : ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (T : TerminalPrimeTriple (ofNumberField K) (carrierProp22 K s D m₁ n₁ l₁ hB))
    (hρ : T.rho = (D.ρ : FF K s)) (hm : T.m1 = (m₁ : FF K s)) (hn : T.n1 = (n₁ : FF K s))
    (hSel : SelmerUpperBound (carrierProp22 K s D m₁ n₁ l₁ hB) X.classical.kummerMap (zeta_eq K s)) :
    ConcreteCMRankOne (carrierProp22 K s D m₁ n₁ l₁ hB) := by
  classical
  have hrank0 : Module.finrank ℤ (carrierProp22 K s D m₁ n₁ l₁ hB).points = 2 :=
    step2_rank_two_prop22 K s X D hT hB T hρ hm hn hSel
  set E := carrierProp22 K s D m₁ n₁ l₁ hB
  have hz : E.zeta ^ 2 + E.zeta + 1 = 0 := zeta_eq K s
  have hell : (markedCurve ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s)).IsElliptic :=
    model_isElliptic hB
  have : Module.Finite ℤ E.points := X.classical.mordellWeil (FF K s) (markedCurve _)
  have hrank : Module.finrank ℤ E.points = 2 := hrank0
  have hcm : ∀ P : E.points, cm E hz (cm E hz P) + cm E hz P + P = 0 := fun P => by
    rw [add_assoc, add_comm (cm E hz P) P, cm_add_rotate E hz P, add_neg_cancel]
  -- `δ_φ(0, -B) = [B] ≠ 0` because `v_{(n₁)}(B) = 1`, hence `ker φ ∩ im φ = 0`
  have hδ : kummerHom E X.classical.kummerMap hz (kernelPointNegB E) ≠ 0 := by
    set wn := placeOf n₁ hT.prime_n
    have hTval : (kummerUnit E (kernelPointNegB E) : FF K s) =
        -((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) := by
      change (if -E.B = 0 then _ else -E.B) = _
      have hEB : E.B = ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) := rfl
      rw [hEB]
      simp only [neg_eq_zero, hB, ↓reduceIte]
    have hBn : wn.valuation (FF K s) ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) =
        WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
      have hρn : wn.valuation (FF K s) (D.ρ : FF K s) = 1 :=
        valuation_eq_one_of_not_mem wn hT.rho_unit.2.1
      have hmn : wn.valuation (FF K s) (m₁ : FF K s) = 1 :=
        valuation_eq_one_of_not_mem wn (not_mem_span_of_ne hT.prime_n hT.prime_m hT.ne_mn.symm)
      have hnn : wn.valuation (FF K s) (n₁ : FF K s) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
        valuation_placeOf_self n₁ hT.prime_n
      have hln : wn.valuation (FF K s) (l₁ : FF K s) = 1 :=
        valuation_eq_one_of_not_mem wn (not_mem_span_of_ne hT.prime_n hT.prime_l hT.ne_nl)
      push_cast; simp only [map_mul, hρn, hmn, hnn, hln, one_mul, mul_one]
    have h1 : cubeClassValuation wn (kummerHom E X.classical.kummerMap hz (kernelPointNegB E)) = 1 := by
      rw [kummerHom_apply, cubeClassValuation_of_value wn _ 1]
      · simp
      · rw [hTval, Valuation.map_neg]; exact hBn
    intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
  have hneg0 : -kernelPointZeroY E = kernelPointNegB E := by
    refine (WeierstrassCurve.Affine.Point.neg_some (model_nonsingular E.B_ne_zero (by simp) :
      E.curve.toAffine.Nonsingular 0 0)).trans ?_
    change WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨rfl, by simp [WeierstrassCurve.Affine.negY, model]⟩
  have hker : ∀ x y : E.points, x = y - cm E hz y → x - cm E hz x = 0 → x = 0 := by
    intro x y hxy hx
    have hTnot : kernelPointNegB E ∉ (phi E hz).range :=
      fun h => hδ ((kummerHom_eq_zero_iff E X.classical.kummerMap hz _).mpr h)
    rcases (phi_ker_iff E hz x).mp hx with h | h | h
    · exact h
    · exfalso; apply hTnot; refine ⟨-y, ?_⟩
      change -y - cm E hz (-y) = _
      rw [map_neg, ← hneg0, ← h, hxy]; abel
    · exfalso; apply hTnot; exact ⟨y, by rw [← h, hxy]; rfl⟩
  have htors : ∀ P : E.points, IsOfFinAddOrder P → (3 : ℕ) • P = 0 :=
    three_smul_eq_zero_of_isOfFinAddOrder' (cm E hz) hcm hker
      (primeToThreeTorsionFree_prop22 K s X D hT hB)
  obtain ⟨P, hP, hinj, himg⟩ := exists_cmBasis_three_smul' (cm E hz) hcm hrank htors
  refine ⟨P, cm E hz P, hP, hinj, himg, fun a b => ?_⟩
  rw [cm_coordinates_iff E hz, map_add, map_zsmul, map_zsmul, cm_sq_eq' (cm E hz) hcm P]
  module

/-- **Theorem 2.3 (`ConcreteCMRankOne`) on `carrierProp22` directly from `LocalLineSelmerSetup`!**
Combines `selmerUpperBound_prop22` (with automatic `r₀ ≥ 1`) and `cmRankOne_prop22_of_selmer`
(with automatic `PrimeToThreeTorsionFree` from `FormalLogIntegrality`). -/
theorem cmRankOne_prop22 (X : ExternalInputs) (D : Prop22Datum K s X.classical.kummerMap)
    {tStar : ℕ} {m₁ n₁ l₁ : 𝓞 (FF K s)}
    (hT : Prop22TerminalTripleSpec D.pStar (54 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs) tStar D.a D.ρ m₁ n₁ l₁)
    (hB : ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (T : TerminalPrimeTriple (ofNumberField K) (carrierProp22 K s D m₁ n₁ l₁ hB))
    (hρ : T.rho = (D.ρ : FF K s)) (hm : T.m1 = (m₁ : FF K s)) (hn : T.n1 = (n₁ : FF K s))
    (L : LocalLineSelmerSetup (Fin 3) (CubeClass (FF K s)))
    (hLS : L.S = selmerSubmodule X.classical.kummerMap (zeta_eq K s) (D.ρ : FF K s) (by exact_mod_cast D.hρ_ne))
    (hLS' : L.S' = selmerSubmodule X.classical.kummerMap (zeta_eq K s) _ hB)
    [FiniteDimensional F3 L.S']
    (hCube0 : ∀ u : (FF K s)ˣ, L.localCube 0 (cubeClass u) →
      ∃ t : (placeOf m₁ hT.prime_m).adicCompletion (FF K s),
        algebraMap (FF K s) ((placeOf m₁ hT.prime_m).adicCompletion (FF K s)) (u : FF K s) = t ^ 3)
    (hRec : ∀ x : L.S, ∀ y : L.S', Sec2_SelmerComparison.dotProduct (L.ev x) (L.nu y) = 0) :
    ConcreteCMRankOne (carrierProp22 K s D m₁ n₁ l₁ hB) :=
  cmRankOne_prop22_of_selmer K s X D hT hB T hρ hm hn
    (selmerUpperBound_prop22 K s X D hT hB L hLS hLS' hCube0 hRec)

/-- A `K`-basis of `F = K(√s, ζ₃)` indexed by `Fin 4`. -/
noncomputable def fieldBasisProp22 : Module.Basis (Fin 4) K (FF K s) :=
  Module.finBasisOfFinrankEq K (FF K s) (finrank_FF K s)

/-- **`ResidualClassicalGlue K` on the corrected Proposition 2.2 carrier**, with `cmRankOne` AND
`PrimeToSixTorsionFree` BOTH completely eliminated! -/
noncomputable def glueOfProp22 (X : ExternalInputs) (D : Prop22Datum K s X.classical.kummerMap)
    {tStar : ℕ} {m₁ n₁ l₁ : 𝓞 (FF K s)}
    (hT : Prop22TerminalTripleSpec D.pStar (54 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs) tStar D.a D.ρ m₁ n₁ l₁)
    (hB : ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (T : TerminalPrimeTriple (ofNumberField K) (carrierProp22 K s D m₁ n₁ l₁ hB))
    (hρ : T.rho = (D.ρ : FF K s)) (hm : T.m1 = (m₁ : FF K s)) (hn : T.n1 = (n₁ : FF K s))
    (L : LocalLineSelmerSetup (Fin 3) (CubeClass (FF K s)))
    (hLS : L.S = selmerSubmodule X.classical.kummerMap (zeta_eq K s) (D.ρ : FF K s) (by exact_mod_cast D.hρ_ne))
    (hLS' : L.S' = selmerSubmodule X.classical.kummerMap (zeta_eq K s) _ hB)
    [FiniteDimensional F3 L.S']
    (hCube0 : ∀ u : (FF K s)ˣ, L.localCube 0 (cubeClass u) →
      ∃ t : (placeOf m₁ hT.prime_m).adicCompletion (FF K s),
        algebraMap (FF K s) ((placeOf m₁ hT.prime_m).adicCompletion (FF K s)) (u : FF K s) = t ^ 3)
    (hRec : ∀ x : L.S, ∀ y : L.S', Sec2_SelmerComparison.dotProduct (L.ev x) (L.nu y) = 0)
    (hTG : ∀ P Q : (carrierProp22 K s D m₁ n₁ l₁ hB).points,
      CMBasis (carrierProp22 K s D m₁ n₁ l₁ hB) P Q →
        TubeGateSquaringPremise (carrierProp22 K s D m₁ n₁ l₁ hB) (fieldBasisProp22 K s) P Q)
    (hRecog : ∀ P Q : (carrierProp22 K s D m₁ n₁ l₁ hB).points,
      CMBasis (carrierProp22 K s D m₁ n₁ l₁ hB) P Q →
        RecognitionPremise (carrierProp22 K s D m₁ n₁ l₁ hB) (fieldBasisProp22 K s) P) :
    ResidualClassicalGlue K where
  carrier := carrierProp22 K s D m₁ n₁ l₁ hB
  ιb := Fin 4
  basis := fieldBasisProp22 K s
  cmRankOne := cmRankOne_prop22 K s X D hT hB T hρ hm hn L hLS hLS' hCube0 hRec
  tubeGate := hTG
  recognition := hRecog

/-- **Theorem 1.1 on the corrected Proposition 2.2 carrier**, with `cmRankOne` and ALL torsion
hypotheses (`PrimeToSixTorsionFree`, `PrimeToThreeTorsionFree`) eliminated! -/
theorem theorem_1_1_of_prop22 (X : ExternalInputs) (D : Prop22Datum K s X.classical.kummerMap)
    {tStar : ℕ} {m₁ n₁ l₁ : 𝓞 (FF K s)}
    (hT : Prop22TerminalTripleSpec D.pStar (54 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs) tStar D.a D.ρ m₁ n₁ l₁)
    (hB : ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (T : TerminalPrimeTriple (ofNumberField K) (carrierProp22 K s D m₁ n₁ l₁ hB))
    (hρ : T.rho = (D.ρ : FF K s)) (hm : T.m1 = (m₁ : FF K s)) (hn : T.n1 = (n₁ : FF K s))
    (L : LocalLineSelmerSetup (Fin 3) (CubeClass (FF K s)))
    (hLS : L.S = selmerSubmodule X.classical.kummerMap (zeta_eq K s) (D.ρ : FF K s) (by exact_mod_cast D.hρ_ne))
    (hLS' : L.S' = selmerSubmodule X.classical.kummerMap (zeta_eq K s) _ hB)
    [FiniteDimensional F3 L.S']
    (hCube0 : ∀ u : (FF K s)ˣ, L.localCube 0 (cubeClass u) →
      ∃ t : (placeOf m₁ hT.prime_m).adicCompletion (FF K s),
        algebraMap (FF K s) ((placeOf m₁ hT.prime_m).adicCompletion (FF K s)) (u : FF K s) = t ^ 3)
    (hRec : ∀ x : L.S, ∀ y : L.S', Sec2_SelmerComparison.dotProduct (L.ev x) (L.nu y) = 0)
    (hTG : ∀ P Q : (carrierProp22 K s D m₁ n₁ l₁ hB).points,
      CMBasis (carrierProp22 K s D m₁ n₁ l₁ hB) P Q →
        TubeGateSquaringPremise (carrierProp22 K s D m₁ n₁ l₁ hB) (fieldBasisProp22 K s) P Q)
    (hRecog : ∀ P Q : (carrierProp22 K s D m₁ n₁ l₁ hB).points,
      CMBasis (carrierProp22 K s D m₁ n₁ l₁ hB) P Q →
        RecognitionPremise (carrierProp22 K s D m₁ n₁ l₁ hB) (fieldBasisProp22 K s) P) :
    Theorem1_1_Statement K :=
  theorem_1_1_master X (glueOfProp22 K s X D hT hB T hρ hm hn L hLS hLS' hCube0 hRec hTG hRecog)

end FinalProp22Assembly

/-! ## Axiom audit -/

#print axioms exists_cube_of_sub_one_lt_three_sq
#print axioms isCube_in_completion_of_dvd_sub_cube
#print axioms kummerImage_mul_cube
#print axioms exists_cubic_nonresidue
#print axioms norm_modEq_of_crt_unramified
#print axioms prop22TerminalTriple_of_abhs
#print axioms kummerImage_B_eq_rho_at_C
#print axioms not_localCube_rho_at_m1
#print axioms step1_prop22
#print axioms selmerUpperBound_prop22
#print axioms step2_rank_two_prop22
#print axioms torsion_dichotomy_general
#print axioms no_prime_torsion_of_ramified_place
#print axioms primeToThreeTorsionFree_of_two_ramified_places
#print axioms primeToThreeTorsionFree_prop22
#print axioms primeToThreeTorsionFree_wave3_carrierOf
#print axioms cmRankOne_prop22_of_selmer
#print axioms cmRankOne_prop22
#print axioms glueOfProp22
#print axioms theorem_1_1_of_prop22

end TotallyRealH10.Wave6_CarrierProp22Fix
