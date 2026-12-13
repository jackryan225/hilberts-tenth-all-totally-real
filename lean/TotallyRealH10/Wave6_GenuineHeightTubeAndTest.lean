import TotallyRealH10.Wave4_FinalAssembly

/-!
# Workstream 3A, Wave 2: the genuine height tube, the one-input test, and `Sq` soundness

This file imports only `Wave4_FinalAssembly` (pure Mathlib + `External.ExternalInputs`).

## Part A. The genuine `HeightTube (ofNumberField K)`

* `exists_sq_eq_of_norm_sub_lt`: Hensel square roots in a complete nonarchimedean field.
* `daansSplit_neg_half_of_good`: `(-1, b)_K` splits at every place above an odd prime
  `p ∤ num(b) den(b)`; hence `liesAbove_of_daansRamified`.
* `jaswalContacts_card`, `pullbackPoly_natDegree_eq_eight`: the contact polynomial has degree 8.
* `prop_4_1_tube_strong`: Proposition 4.1 on the Daans tube with `7 ≤ Q`.
* `daansTube_contains_large_rat`: guarded rational completeness of the tube.
* `exists_genuineHeightTube`, `genuineHeightTube`: the record `HeightTube (ofNumberField K)`
  with every field proved, from `ExternalInputs` alone.

## Part B. The one-input test `Test(ξ; ρ_E(P'))`

* `OneTest`, `oneTest_iff`, `oneTest_dioph` (the `test_dioph` field of `RecognitionInputs`).
* `gate_forces_norm_val`: the BB local obstruction in determinant-norm form.
* `oneTest_sound` (the `test_sound` field), from the tube height bound and the single atomic
  local input `LocalNormGate` (the norm decomposition on `K_w ⊗_ℚ F`).
* `OneTestComplete` isolates the `test_complete` field; `recognition_test_fields` packages
  `Test, test_dioph, CH, κ, test_sound, test_complete`.

## Part C. Soundness of `Sq` on curve points

* `sq_sound_of_normDescent`: `Sq T e M₀ P ([z]P) ([w]P) → w = z²` for a suitable `M₀`, from
  `Wave3_FormalLogAndHeight.delta_eq_zero_of_neronTate_and_mahler`, the tube height bound and
  the Mahler lift bound; the remaining input is `NormDescent`.
* `tubeGateArithmetic_of_normDescent`: the body of `TubeGateArithmetic`.

Every declaration depends only on `propext`, `Classical.choice`, `Quot.sound` (audit at the end).
-/

set_option autoImplicit false

namespace TotallyRealH10.Wave6_GenuineHeightTubeAndTest



/-! ## Part A. The genuine height tube -/

section Hensel

variable {L : Type*} [NormedField L] [CompleteSpace L]

/-- The Newton sequence for `u² = d`. -/
noncomputable def newtonSeq (d u₀ : L) : ℕ → L
  | 0 => u₀
  | n + 1 => newtonSeq d u₀ n - (newtonSeq d u₀ n ^ 2 - d) / (2 * newtonSeq d u₀ n)

omit [CompleteSpace L] in
theorem norm_sub_eq_one_of_lt (hna : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {a s : L}
    (ha : ‖a‖ = 1) (hs : ‖s‖ < 1) : ‖a - s‖ = 1 := by
  refine le_antisymm ?_ ?_
  · have := hna a (-s)
    rw [norm_neg, ha, max_eq_left hs.le, ← sub_eq_add_neg] at this
    exact this
  · by_contra hlt
    push Not at hlt
    have := hna (a - s) s
    rw [sub_add_cancel, ha] at this
    exact absurd this (not_le.mpr (max_lt hlt hs))

theorem exists_sq_eq_of_norm_sub_lt (hna : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (d u₀ : L) (h2 : ‖(2 : L)‖ = 1) (hu : ‖u₀‖ = 1) (hd : ‖u₀ ^ 2 - d‖ < 1) :
    ∃ u : L, u ^ 2 = d := by
  set r : ℝ := ‖u₀ ^ 2 - d‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  set a := newtonSeq d u₀ with ha
  have hstep : ∀ n, a (n + 1) = a n - (a n ^ 2 - d) / (2 * a n) := fun n => rfl
  have key : ∀ n : ℕ, ‖a n‖ = 1 ∧ ‖a n ^ 2 - d‖ ≤ r ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨hu, by simp [ha, newtonSeq, hr]⟩
    | succ n ih =>
      obtain ⟨h1, h2'⟩ := ih
      have hle : ‖a n ^ 2 - d‖ ≤ r := h2'.trans (pow_le_of_le_one hr0 hd.le (Nat.succ_ne_zero n))
      have hden : ‖2 * a n‖ = 1 := by rw [norm_mul, h2, h1, one_mul]
      have hne : (2 * a n) ≠ 0 := fun h => by rw [h, norm_zero] at hden; exact zero_ne_one hden
      have hs : ‖(a n ^ 2 - d) / (2 * a n)‖ = ‖a n ^ 2 - d‖ := by
        rw [norm_div, hden, div_one]
      refine ⟨?_, ?_⟩
      · rw [hstep]
        exact norm_sub_eq_one_of_lt hna h1 (hs ▸ hle.trans_lt hd)
      · have h2ne : (2 : L) ≠ 0 := left_ne_zero_of_mul hne
        have han : a n ≠ 0 := right_ne_zero_of_mul hne
        have hid : a (n + 1) ^ 2 - d = (a n ^ 2 - d) ^ 2 / (2 * a n) ^ 2 := by
          rw [hstep]
          field_simp
          ring
        have hnorm : ‖a (n + 1) ^ 2 - d‖ = ‖a n ^ 2 - d‖ * ‖a n ^ 2 - d‖ := by
          rw [hid, norm_div, norm_pow, norm_pow, hden, one_pow, div_one, sq]
        rw [hnorm, pow_succ r (n + 1)]
        exact mul_le_mul h2' hle (norm_nonneg _) (pow_nonneg hr0 _)
  have hdist : ∀ n, dist (a n) (a (n + 1)) ≤ 1 * r ^ n := by
    intro n
    obtain ⟨h1, h2'⟩ := key n
    have hden : ‖2 * a n‖ = 1 := by rw [norm_mul, h2, h1, one_mul]
    rw [dist_eq_norm, hstep, sub_sub_cancel, norm_div, hden, div_one, one_mul]
    exact h2'.trans (pow_le_pow_of_le_one hr0 hd.le (Nat.le_succ n))
  have hc : CauchySeq a := cauchySeq_of_le_geometric r 1 hd hdist
  obtain ⟨u, hu'⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨u, ?_⟩
  have h1 : Filter.Tendsto (fun n => a n ^ 2 - d) Filter.atTop (nhds (u ^ 2 - d)) :=
    (hu'.pow 2).sub_const d
  have h0 : Filter.Tendsto (fun n => a n ^ 2 - d) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun n => (key n).2) ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hd).comp (Filter.tendsto_add_atTop_nat 1)
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h0)

end Hensel

section Split

open IsDedekindDomain NumberField TotallyRealH10 TotallyRealH10.External
open TotallyRealH10.Sec4_QuaternionRamification (v_algebraMap valuation_intCast_eq_one)

variable {K : Type} [Field K] [NumberField K]

/-- Every finite place lies above a rational prime dividing any `n ≥ 2` it contains. -/
theorem exists_prime_dvd_liesAbove (w : Place K) :
    ∀ n : ℕ, 2 ≤ n → ((n : ℤ) : 𝓞 K) ∈ w.asIdeal → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ LiesAbove w p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hmem
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hcast : ((n : ℤ) : 𝓞 K) = ((n.minFac : ℤ) : 𝓞 K) * ((m : ℤ) : 𝓞 K) := by
      conv_lhs => rw [hm]
      push_cast
      ring
    rw [hcast] at hmem
    rcases w.isPrime.mem_or_mem hmem with h | h
    · exact ⟨n.minFac, hp, Nat.minFac_dvd n, h⟩
    · have hm0 : m ≠ 0 := by rintro rfl; omega
      have hm1 : m ≠ 1 := by
        rintro rfl
        apply w.isPrime.ne_top
        rw [Ideal.eq_top_iff_one]
        simpa using h
      have hlt : m < n := by
        have := hp.two_le
        nlinarith
      obtain ⟨q, hq, hqm, hqw⟩ := ih m hlt (by omega) h
      exact ⟨q, hq, hqm.trans (Dvd.intro_left _ hm.symm), hqw⟩

theorem exists_prime_liesAbove (w : Place K) : ∃ p : ℕ, p.Prime ∧ LiesAbove w p := by
  have h1 : 1 < Ideal.absNorm w.asIdeal := HeightOneSpectrum.one_lt_absNorm w
  have hmem : ((Ideal.absNorm w.asIdeal : ℤ) : 𝓞 K) ∈ w.asIdeal := by
    simpa using Ideal.absNorm_mem w.asIdeal
  obtain ⟨p, hp, -, hw⟩ := exists_prime_dvd_liesAbove w _ h1 hmem
  exact ⟨p, hp, hw⟩

/-- The `w`-adic norm of a rational integer prime to the residue characteristic is `1`. -/
theorem norm_intCast_eq_one (w : Place K) (p : ℕ) (hp : p.Prime) (hw : LiesAbove w p)
    (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) : ‖((n : ℤ) : w.adicCompletion K)‖ = 1 := by
  rw [Valued.toNormedField.norm_eq_one_iff]
  have : ((n : ℤ) : w.adicCompletion K) = algebraMap K (w.adicCompletion K) (n : K) := by simp
  rw [this, v_algebraMap]
  exact valuation_intCast_eq_one w p hp hw n hn

theorem norm_intCast_lt_one (w : Place K) (p : ℕ) (hw : LiesAbove w p)
    (n : ℤ) (hn : (p : ℤ) ∣ n) : ‖((n : ℤ) : w.adicCompletion K)‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff]
  have : ((n : ℤ) : w.adicCompletion K) = algebraMap K (w.adicCompletion K)
      (algebraMap (𝓞 K) K ((n : ℤ) : 𝓞 K)) := by simp
  rw [this, v_algebraMap, HeightOneSpectrum.valuation_lt_one_iff_mem]
  obtain ⟨k, rfl⟩ := hn
  have hw' : ((p : ℤ) : 𝓞 K) ∈ w.asIdeal := hw
  rw [Int.cast_mul]
  exact Ideal.mul_mem_right _ _ hw'

/-- **`(-1, b)_w` splits at good places.** For a rational `b ≠ 0` and a place `w` above an odd
prime `p` prime to the numerator and denominator of `b`, the algebra `[-1/2, b)_K` splits over
`K_w`: `b = x² + xy + y²/2` is solvable in `K_w` (Chevalley–Warning modulo `p`, then Hensel). -/
theorem split_algebra {L : Type*} [Field L] (u v m n : L) (hn : n ≠ 0) (h2 : (2 : L) ≠ 0)
    (huv : u ^ 2 + v ^ 2 = 4 * m * n) :
    m / n = ((u - v) / (2 * n)) ^ 2 + ((u - v) / (2 * n)) * (v / n) - (-1 / 2) * (v / n) ^ 2 := by
  field_simp
  linear_combination (-1 : L) * huv

theorem daansSplit_neg_half_of_good (w : Place K) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : LiesAbove w p) (b : ℚ) (hnum : ¬ (p : ℤ) ∣ b.num) (hden : ¬ p ∣ b.den) :
    DaansSplit (algebraMap K (w.adicCompletion K) (-1 / 2 : K))
      (algebraMap K (w.adicCompletion K) (b : K)) := by
  classical
  have := Fact.mk hp
  set m : ℤ := b.num with hm
  set n : ℤ := (b.den : ℤ) with hn
  have hpn : ¬ (p : ℤ) ∣ n := by rw [hn]; exact_mod_cast hden
  have hp2' : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have h' : p ∣ 2 := by exact_mod_cast h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  set c : ℤ := 4 * m * n with hc
  have hpc : ¬ (p : ℤ) ∣ c := by
    rw [hc]
    intro h
    rcases hpz.dvd_or_dvd h with h | h
    · rcases hpz.dvd_or_dvd h with h | h
      · exact hp2' (by
          have : (4 : ℤ) = 2 * 2 := by norm_num
          rw [this] at h
          rcases hpz.dvd_or_dvd h with h | h <;> exact h)
      · exact hnum h
    · exact hpn h
  -- a solution modulo `p`
  obtain ⟨a₀, b₀, hab⟩ := ZMod.sq_add_sq p (c : ZMod p)
  obtain ⟨u₀, rfl⟩ := ZMod.intCast_surjective a₀
  obtain ⟨v₀, rfl⟩ := ZMod.intCast_surjective b₀
  have hdvd : (p : ℤ) ∣ u₀ ^ 2 + v₀ ^ 2 - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hab, sub_self]
  -- one of `u₀, v₀` is prime to `p`; by symmetry it is `u₀`
  have key : ∀ u₁ v₁ : ℤ, (p : ℤ) ∣ u₁ ^ 2 + v₁ ^ 2 - c → ¬ (p : ℤ) ∣ u₁ →
      ∃ u : w.adicCompletion K, u ^ 2 + ((v₁ : ℤ) : w.adicCompletion K) ^ 2 = ((c : ℤ) : w.adicCompletion K) := by
    intro u₁ v₁ hd hu₁
    have h2 : ‖(2 : w.adicCompletion K)‖ = 1 := by
      have := norm_intCast_eq_one w p hp hw 2 hp2'
      simpa using this
    have hu : ‖((u₁ : ℤ) : w.adicCompletion K)‖ = 1 := norm_intCast_eq_one w p hp hw u₁ hu₁
    have hd' : ‖((u₁ : ℤ) : w.adicCompletion K) ^ 2 - ((c - v₁ ^ 2 : ℤ) : w.adicCompletion K)‖ < 1 := by
      have := norm_intCast_lt_one w p hw (u₁ ^ 2 + v₁ ^ 2 - c) hd
      have e : ((u₁ ^ 2 + v₁ ^ 2 - c : ℤ) : w.adicCompletion K) = ((u₁ : ℤ) : w.adicCompletion K) ^ 2 - ((c - v₁ ^ 2 : ℤ) : w.adicCompletion K) := by
        push_cast; ring
      rwa [e] at this
    obtain ⟨u, hu2⟩ := exists_sq_eq_of_norm_sub_lt
      (Valued.isNonarchimedean_norm (w.adicCompletion K) (WithZero (Multiplicative ℤ))) _ _ h2 hu hd'
    refine ⟨u, ?_⟩
    rw [hu2]
    push_cast
    ring
  have hsol : ∃ u v : w.adicCompletion K, u ^ 2 + v ^ 2 = ((c : ℤ) : w.adicCompletion K) := by
    by_cases hu₀ : (p : ℤ) ∣ u₀
    · have hv₀ : ¬ (p : ℤ) ∣ v₀ := by
        intro hv₀
        apply hpc
        have h1 : (p : ℤ) ∣ u₀ ^ 2 + v₀ ^ 2 :=
          dvd_add (Dvd.dvd.pow hu₀ two_ne_zero) (Dvd.dvd.pow hv₀ two_ne_zero)
        have := dvd_sub h1 hdvd
        simpa using this
      obtain ⟨u, hu⟩ := key v₀ u₀ (by rwa [add_comm]) hv₀
      exact ⟨_, u, by rw [add_comm]; exact hu⟩
    · obtain ⟨u, hu⟩ := key u₀ v₀ hdvd hu₀
      exact ⟨u, _, hu⟩
  obtain ⟨u, v, huv⟩ := hsol
  -- assemble `x, y`
  have hnL : ((n : ℤ) : w.adicCompletion K) ≠ 0 := by
    have h0 : (n : K) ≠ 0 := by
      rw [hn]
      exact_mod_cast b.den_ne_zero
    have : ((n : ℤ) : w.adicCompletion K) = algebraMap K (w.adicCompletion K) (n : K) := by simp
    rw [this]
    exact (map_ne_zero _).mpr h0
  have h2L : (2 : w.adicCompletion K) ≠ 0 := by
    have : (2 : w.adicCompletion K) = algebraMap K (w.adicCompletion K) 2 := (map_ofNat _ 2).symm
    rw [this]
    exact (map_ne_zero _).mpr two_ne_zero
  have hbL : algebraMap K (w.adicCompletion K) (b : K) = ((m : ℤ) : w.adicCompletion K) / ((n : ℤ) : w.adicCompletion K) := by
    have : (b : K) = (m : K) / (n : K) := by
      rw [hm, hn]
      push_cast
      exact Rat.cast_def b
    rw [this, map_div₀, map_intCast, map_intCast]
  have haL : algebraMap K (w.adicCompletion K) (-1 / 2 : K) = -1 / 2 := by
    rw [map_div₀, map_neg, map_one, map_ofNat]
  refine ⟨(u - v) / (2 * ((n : ℤ) : w.adicCompletion K)), v / ((n : ℤ) : w.adicCompletion K), ?_⟩
  rw [hbL, haL]
  have hc' : ((c : ℤ) : w.adicCompletion K) = 4 * ((m : ℤ) : w.adicCompletion K) * ((n : ℤ) : w.adicCompletion K) := by
    rw [hc]; push_cast; ring
  rw [hc'] at huv
  exact split_algebra _ _ _ _ hnL h2L huv

end Split


section Contacts

open TotallyRealH10 TotallyRealH10.External

theorem jaswalContacts_sorted (q : ℕ) (hq : 7 ≤ q) :
    ∃ g2 g3 g4 g5 g6 : ℚ, jaswalContacts q = [0, g2, g3, g4, g5, g6] ∧
      -1 < g2 ∧ g2 < g4 ∧ g4 < g6 ∧ g6 < 0 ∧ 0 < g5 ∧ g5 < g3 := by
  have hx : (7 : ℚ) ≤ q := by exact_mod_cast hq
  set x : ℚ := (q : ℚ) with hxdef
  have hD : (0 : ℚ) < x ^ 2 + 3 := by positivity
  have h3 : (0 : ℚ) < x - 3 := by linarith
  have h1 : (0 : ℚ) < x + 1 := by linarith
  have hx0 : (0 : ℚ) < x := by linarith
  have hA : (0 : ℚ) < (x - 3) * (x + 1) := mul_pos h3 h1
  have hAD : (0 : ℚ) < (x - 3) * (x + 1) * (x ^ 2 + 3) := mul_pos hA hD
  have hxD : (0 : ℚ) < x * (x ^ 2 + 3) := mul_pos hx0 hD
  have h4xD : (0 : ℚ) < 4 * x * (x ^ 2 + 3) := by positivity
  refine ⟨_, _, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold jaswalD
    rw [lt_div_iff₀ hAD]
    nlinarith [mul_pos hA hD, mul_pos h3 h1]
  · unfold jaswalD
    rw [div_lt_div_iff₀ hAD hxD]
    nlinarith [mul_pos hA hD, mul_pos hx0 hD, mul_pos (mul_pos hx0 hD) hD]
  · unfold jaswalD
    rw [div_lt_div_iff₀ hxD hD]
    nlinarith [mul_pos hD hD]
  · unfold jaswalD
    exact div_neg_of_neg_of_pos (by norm_num) hD
  · unfold jaswalD
    exact div_pos (mul_pos (by linarith) (by linarith)) h4xD
  · unfold jaswalD
    rw [div_lt_div_iff₀ h4xD hD]
    nlinarith [mul_pos hD hD, mul_pos (mul_pos hx0 hD) hD, mul_pos hx0 (mul_pos hD hD)]

theorem jaswalContacts_card (q : ℕ) (hq : 7 ≤ q) : (jaswalContacts q).toFinset.card = 6 := by
  obtain ⟨g2, g3, g4, g5, g6, hl, h1, h2, h3, h4, h5, h6⟩ := jaswalContacts_sorted q hq
  rw [List.toFinset_card_of_nodup]
  · rw [hl]; rfl
  · rw [hl]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      (intro h; linarith)

theorem jaswalContacts_gt_neg_one (q : ℕ) (hq : 7 ≤ q) : ∀ γ ∈ jaswalContacts q, -1 < γ := by
  obtain ⟨g2, g3, g4, g5, g6, hl, h1, h2, h3, h4, h5, h6⟩ := jaswalContacts_sorted q hq
  intro γ hγ
  rw [hl] at hγ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
  rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

end Contacts

section Tube

open IsDedekindDomain NumberField TotallyRealH10 TotallyRealH10.External
open Sec4_TubeArithmetic Sec4_NumberFieldPullback Wave3_TubeAndGate
open TotallyRealH10.Wave3_CarrierAndFrobenius (ofNumberField)

variable {K : Type} [Field K] [NumberField K]

/-- Every place at which `(-1, b)_K` ramifies lies above a prime dividing `2 · num b · den b`. -/
theorem liesAbove_of_daansRamified (b : ℚ) (w : External.Place K)
    (h : DaansRamified (-1 / 2 : K) (b : K) w) :
    LiesAbove w (2 * b.num.natAbs * b.den) := by
  obtain ⟨p, hp, hw⟩ := exists_prime_liesAbove w
  have hdvd : p ∣ 2 * b.num.natAbs * b.den := by
    by_contra hnd
    have hp2 : p ≠ 2 := by
      rintro rfl; exact hnd (Dvd.dvd.mul_right (Dvd.intro _ rfl) _)
    have hnum : ¬ (p : ℤ) ∣ b.num := by
      intro hd
      exact hnd (Dvd.dvd.mul_right (Dvd.dvd.mul_left (Int.natCast_dvd.mp hd) _) _)
    have hden : ¬ p ∣ b.den := fun hd => hnd (Dvd.dvd.mul_left hd _)
    exact h (daansSplit_neg_half_of_good w p hp hp2 hw b hnum hden)
  obtain ⟨c, hc⟩ := hdvd
  have hw' : ((p : ℤ) : 𝓞 K) ∈ w.asIdeal := hw
  show (((2 * b.num.natAbs * b.den : ℕ) : ℤ) : 𝓞 K) ∈ w.asIdeal
  rw [hc, Nat.cast_mul, Int.cast_mul]
  exact Ideal.mul_mem_right _ _ hw'

variable [NumberField.IsTotallyReal K]

/-- **Proposition 4.1 on the Daans tube, with the modulus bound `7 ≤ Q`.** -/
theorem prop_4_1_tube_strong (X : ExternalInputs) :
    ∃ (q Q : ℕ) (b b' : ℚ) (S : Finset (External.Place K)) (CH κ : ℝ),
      7 ≤ q ∧ 7 ≤ Q ∧ 0 < b ∧ 0 < b' ∧ 0 < CH ∧ 0 < κ ∧
      IsDiophantine (DaansTube (Q : ℚ) (-1 / 2 : K) (b : K) (-1 / 2) (b' : K)) ∧
      ∀ ξ : K, DaansTube (Q : ℚ) (-1 / 2 : K) (b : K) (-1 / 2) (b' : K) ξ →
        Polynomial.aeval ξ (pullbackPoly Q (jaswalContacts q).toFinset) ≠ 0 ∧
        genuineWeilHeight K ξ ≤
          CH * genuineOddContactNorm K S
            (Polynomial.aeval ξ (pullbackPoly Q (jaswalContacts q).toFinset)) ^ κ := by
  obtain ⟨q, Q, b, b', R, S, CH, κ, hq, hQ, hb, hb', hCH, hκ, hR, h3n, h3, hmain⟩ :=
    prop_4_1_from_external (K := K) X
  have hQ7 : 7 ≤ Q := by
    by_cases hs : ∃ r : K, r ^ 2 = 3
    · obtain ⟨q', hq'p, -, hQq, -, -⟩ := h3 hs
      rw [hQq]
      calc 7 ≤ q * 1 := by omega
        _ ≤ q * q' := Nat.mul_le_mul_left _ hq'p.pos
    · rw [(h3n hs).1]; exact hq
  refine ⟨q, Q, b, b', S, CH, κ, hq, hQ7, hb, hb', hCH, hκ,
    tube_isDiophantine_neg_one X.published.daans_5_2 Q hb hb', fun ξ ⟨hξ, h2, hT⟩ => ?_⟩
  refine hmain ξ hξ h2 fun w hw => ?_
  obtain ⟨p, hp, hp4, -, hun, hnorm, hvb, hvb'⟩ := hR w hw
  exact hT w
    (Wave4_FinalAssembly.negOneQuaternionRamified_holds K b p w hp hp4 hun hnorm hvb)
    (Wave4_FinalAssembly.negOneQuaternionRamified_holds K b' p w hp hp4 hun hnorm hvb')

/-- The pulled-back contact polynomial has degree `8`. -/
theorem pullbackPoly_natDegree_eq_eight (q Q : ℕ) (hq : 7 ≤ q) (hQ : 7 ≤ Q) :
    (pullbackPoly Q (jaswalContacts q).toFinset).natDegree = 8 := by
  have hQ' : (7 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hQ
  have hc : ∀ γ ∈ (jaswalContacts q).toFinset, -1 < γ ∧ γ < 1 := by
    intro γ hγ
    rw [List.mem_toFinset] at hγ
    exact ⟨jaswalContacts_gt_neg_one q hq γ hγ, jaswalContacts_lt_one q hq γ hγ⟩
  rw [pullbackPoly_natDegree]
  exact pullbackRoots_card (Q : ℚ) (jaswalContacts q).toFinset hQ' (jaswalContacts_card q hq) hc

/-- **Guarded rational completeness of the `(-1, b)`, `(-1, b')` Daans tube.** -/
theorem daansTube_contains_large_rat (Q : ℕ) (b b' : ℚ)
    (I : Finset (External.Place K))
    (hI : ∀ w : External.Place K, LiesAbove w (2 * b.num.natAbs * b.den) → w ∈ I)
    (r : ℚ) (hr : ((2 * Q : ℕ) : ℚ) < r)
    (hint : ∀ w ∈ I, 0 ≤ vw K w (algebraMap ℚ K r⁻¹)) :
    DaansTube (Q : ℚ) (-1 / 2 : K) (b : K) (-1 / 2) (b' : K) (algebraMap ℚ K r) := by
  have hr' : 2 * (Q : ℚ) < r := by push_cast at hr; exact hr
  have hr0 : r ≠ 0 := by
    intro h; rw [h] at hr'
    have : (0 : ℚ) ≤ Q := Nat.cast_nonneg Q
    linarith
  have hrK : (r : K) ≠ 0 := by exact_mod_cast hr0
  obtain ⟨x₁, x₂, x₃, x₄, h1, h2⟩ := fourSquareCondition_of_rat_gt (K := K) hr'
  rw [eq_ratCast]
  refine ⟨hrK, ⟨_, _, _, _, h1, h2⟩, fun w h _ => ?_⟩
  rw [valuation_le_one_iff_vw_nonneg w (inv_ne_zero hrK)]
  have := hint w (hI w (liesAbove_of_daansRamified b w h))
  rw [eq_ratCast, Rat.cast_inv] at this
  exact this

/-- The `HeightTube` record of a Daans tube with a pulled-back height inequality. -/
noncomputable def mkHeightTube (S I : Finset (ofNumberField K).Place) (Q : ℕ) (hQ : 0 < Q)
    (G : Polynomial ℚ) (hG : G.Monic) (hG8 : G.natDegree = 8)
    (inTube : (ofNumberField K).carrier → Prop) (hdio : IsDiophantine inTube)
    (κ CH : ℝ) (hκ : 0 < κ) (hCH : 0 < CH)
    (hbound : ∀ ξ : (ofNumberField K).carrier, inTube ξ →
      (ofNumberField K).height ξ ≤
        CH * ((ofNumberField K).oddContactNorm S (Polynomial.aeval ξ G)) ^ κ)
    (hrat : ∃ M : ℕ, 2 * Q ≤ M ∧ ∀ r : ℚ, (M : ℚ) < r →
      (∀ w ∈ I, 0 ≤ (ofNumberField K).val w (algebraMap ℚ (ofNumberField K).carrier r⁻¹)) →
      inTube (algebraMap ℚ (ofNumberField K).carrier r)) :
    HeightTube (ofNumberField K) where
  badPlaces := S
  pullbackQ := Q
  pullbackQ_pos := hQ
  integralityPlaces := I
  contactPoly := G
  contactPoly_monic := hG
  contactPoly_deg := hG8
  inTube := inTube
  inTube_dioph := hdio
  kappa := κ
  kappa_pos := hκ
  C_H := CH
  C_H_pos := hCH
  height_bound := hbound
  contains_large_rat := hrat

omit [NumberField.IsTotallyReal K] in
theorem mkHeightTube_contactPoly (S I : Finset (ofNumberField K).Place) (Q : ℕ) (hQ : 0 < Q)
    (G : Polynomial ℚ) (hG : G.Monic) (hG8 : G.natDegree = 8)
    (inTube : (ofNumberField K).carrier → Prop) (hdio : IsDiophantine inTube)
    (κ CH : ℝ) (hκ : 0 < κ) (hCH : 0 < CH)
    (hbound : ∀ ξ : (ofNumberField K).carrier, inTube ξ →
      (ofNumberField K).height ξ ≤
        CH * ((ofNumberField K).oddContactNorm S (Polynomial.aeval ξ G)) ^ κ)
    (hrat : ∃ M : ℕ, 2 * Q ≤ M ∧ ∀ r : ℚ, (M : ℚ) < r →
      (∀ w ∈ I, 0 ≤ (ofNumberField K).val w (algebraMap ℚ (ofNumberField K).carrier r⁻¹)) →
      inTube (algebraMap ℚ (ofNumberField K).carrier r)) :
    (mkHeightTube S I Q hQ G hG hG8 inTube hdio κ CH hκ hCH hbound hrat).contactPoly = G :=
  rfl

/-- **The genuine height tube over `ofNumberField K`.** -/
theorem exists_genuineHeightTube (X : ExternalInputs) :
    ∃ (T : HeightTube (ofNumberField K)) (q Q : ℕ) (b b' : ℚ),
      7 ≤ q ∧ 7 ≤ Q ∧ 0 < b ∧ 0 < b' ∧ T.pullbackQ = Q ∧
      T.contactPoly = pullbackPoly Q (jaswalContacts q).toFinset ∧
      (∀ ξ : K, T.inTube ξ ↔ DaansTube (Q : ℚ) (-1 / 2 : K) (b : K) (-1 / 2) (b' : K) ξ) ∧
      (∀ w : External.Place K, w ∈ T.integralityPlaces ↔ LiesAbove w (2 * b.num.natAbs * b.den)) ∧
      (∀ ξ : K, T.inTube ξ → Polynomial.aeval ξ T.contactPoly ≠ 0) ∧
      (∀ ξ : K, T.inTube ξ →
        genuineWeilHeight K ξ ≤
          T.C_H * genuineOddContactNorm K T.badPlaces (Polynomial.aeval ξ T.contactPoly) ^
            T.kappa) := by
  obtain ⟨q, Q, b, b', S, CH, κ, hq, hQ, hb, hb', hCH, hκ, hdio, hmain⟩ :=
    prop_4_1_tube_strong (K := K) X
  have hN : 2 * b.num.natAbs * b.den ≠ 0 := by
    have h1 : b.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hb.ne')
    have h2 : b.den ≠ 0 := b.den_ne_zero
    positivity
  have hfin := finite_liesAbove (K := K) hN
  have h3 : ∃ M : ℕ, 2 * Q ≤ M ∧
      ∀ r : ℚ, (M : ℚ) < r →
        (∀ w ∈ hfin.toFinset, 0 ≤ (ofNumberField K).val w
          (algebraMap ℚ (ofNumberField K).carrier r⁻¹)) →
        DaansTube (Q : ℚ) (-1 / 2 : K) (b : K) (-1 / 2) (b' : K)
          (algebraMap ℚ (ofNumberField K).carrier r) :=
    ⟨2 * Q, le_refl _, fun r hr hint =>
        daansTube_contains_large_rat Q b b' hfin.toFinset
          (fun w hw => hfin.mem_toFinset.mpr hw) r hr hint⟩
  have hb2 : ∀ ξ : (ofNumberField K).carrier,
      DaansTube (Q : ℚ) (-1 / 2 : K) (b : K) (-1 / 2) (b' : K) ξ →
      (ofNumberField K).height ξ ≤ CH * ((ofNumberField K).oddContactNorm S
        (Polynomial.aeval ξ (pullbackPoly Q (jaswalContacts q).toFinset))) ^ κ :=
    fun ξ hξ => (hmain ξ hξ).2
  obtain ⟨T, eQ, eP, eT, eI, eS, eC, eκ⟩ : ∃ T : HeightTube (ofNumberField K),
      T.pullbackQ = Q ∧ T.contactPoly = pullbackPoly Q (jaswalContacts q).toFinset ∧
      T.inTube = DaansTube (Q : ℚ) (-1 / 2 : K) (b : K) (-1 / 2) (b' : K) ∧
      T.integralityPlaces = hfin.toFinset ∧ T.badPlaces = S ∧ T.C_H = CH ∧ T.kappa = κ :=
    ⟨mkHeightTube (K := K) S hfin.toFinset Q (by omega)
      (pullbackPoly Q (jaswalContacts q).toFinset) (pullbackPoly_monic _ _)
      (pullbackPoly_natDegree_eq_eight q Q hq hQ)
      (DaansTube (Q : ℚ) (-1 / 2 : K) (b : K) (-1 / 2) (b' : K)) hdio κ CH hκ hCH hb2 h3,
      rfl, mkHeightTube_contactPoly _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨T, q, Q, b, b', hq, hQ, hb, hb', eQ, eP, ?_, ?_, ?_, ?_⟩
  · intro ξ; rw [eT]
  · intro w; rw [eI]; exact hfin.mem_toFinset
  · intro ξ hξ; rw [eT] at hξ; rw [eP]; exact (hmain ξ hξ).1
  · intro ξ hξ; rw [eT] at hξ; rw [eP, eS, eC, eκ]; exact (hmain ξ hξ).2

/-- **The genuine height tube** of a totally real number field, chosen from
`exists_genuineHeightTube`. -/
noncomputable def genuineHeightTube (X : ExternalInputs) : HeightTube (ofNumberField K) :=
  (exists_genuineHeightTube (K := K) X).choose

/-- The defining properties of `genuineHeightTube`. -/
theorem genuineHeightTube_spec (X : ExternalInputs) :
    ∃ (q Q : ℕ) (b b' : ℚ),
      7 ≤ q ∧ 7 ≤ Q ∧ 0 < b ∧ 0 < b' ∧ (genuineHeightTube (K := K) X).pullbackQ = Q ∧
      (genuineHeightTube (K := K) X).contactPoly = pullbackPoly Q (jaswalContacts q).toFinset ∧
      (∀ ξ : K, (genuineHeightTube (K := K) X).inTube ξ ↔
        DaansTube (Q : ℚ) (-1 / 2 : K) (b : K) (-1 / 2) (b' : K) ξ) ∧
      (∀ w : External.Place K, w ∈ (genuineHeightTube (K := K) X).integralityPlaces ↔
        LiesAbove w (2 * b.num.natAbs * b.den)) ∧
      (∀ ξ : K, (genuineHeightTube (K := K) X).inTube ξ →
        Polynomial.aeval ξ (genuineHeightTube (K := K) X).contactPoly ≠ 0) ∧
      (∀ ξ : K, (genuineHeightTube (K := K) X).inTube ξ →
        genuineWeilHeight K ξ ≤
          (genuineHeightTube (K := K) X).C_H *
            genuineOddContactNorm K (genuineHeightTube (K := K) X).badPlaces
              (Polynomial.aeval ξ (genuineHeightTube (K := K) X).contactPoly) ^
            (genuineHeightTube (K := K) X).kappa) :=
  (exists_genuineHeightTube (K := K) X).choose_spec

end Tube

/-! ## Part B. The one-input test `Test(ξ; ρ_E(P'))` -/

section PartB

open scoped TensorProduct
open IsDedekindDomain NumberField
open TotallyRealH10 TotallyRealH10.External TotallyRealH10.FieldCoordinateEquations
open TotallyRealH10.Sec4_TubeArithmetic (vw vw_zero vw_one vw_mul vw_inv vw_sub_of_lt vw_sub_of_gt
  vw_eq_zero_of_not_mem finite_setOf_vw_pos genuineOddContactNorm_eq normW one_le_normW)
open TotallyRealH10.Sec6_EllipticDiophantine TotallyRealH10.Sec6_MarkedSquaring
open TotallyRealH10.Wave3_TubeAndGate
open TotallyRealH10.Wave3_CarrierAndFrobenius (ofNumberField)
open TotallyRealH10.Sec7_NumberFieldRecognition (ord)

section OneTest

variable {K : TotallyRealField} {E : MarkedCarrier K} [CharZero E.F] [Module.Finite ℚ E.F]

/-- **The one-group one-input test `Test(ξ; ρ_E(P'))` of §5 / §7.1.** -/
def OneTest (T : HeightTube K) (ξ : K.carrier) (P' : E.points) : Prop :=
  xCoord P' ≠ 0 ∧ Sec6_MarkedSquaring.GatedTest (I := Unit) (J := Unit) T ξ (fun _ _ => rho P')

/-- The one-input test in terms of the single tensor lift `Y` of `ρ_E(P') = 1 / x(P')`. -/
theorem oneTest_iff (T : HeightTube K) (ξ : K.carrier) (P' : E.points) :
    OneTest T ξ P' ↔ T.inTube ξ ∧ ∃ Y : EtaleTensor K E, project Y * xCoord P' = 1 ∧
      Wave3_TubeAndGate.GatedTest (contact T ξ) (fun (_ _ : Unit) => Y) := by
  constructor
  · rintro ⟨hx, hT, Y, Yinv, hY, hinv, hne, c, s, t, z, hc, hBB⟩
    refine ⟨hT, Y () (), ?_, Yinv, fun i j => hinv i j, hne, s, t, z, ?_⟩
    · rw [hY, rho, inv_mul_cancel₀ hx]
    · have hne' : contact T ξ + Sec5_LocalGate.gatedNorm (contact T ξ) Yinv ^ 2 ≠ 0 := hne
      have hc0 : c * (contact T ξ + Sec5_LocalGate.gatedNorm (contact T ξ) Yinv ^ 2) ^ 2 =
          2 * contact T ξ := hc
      have hc' : Sec5_LocalGate.gateParameter (contact T ξ)
          (Sec5_LocalGate.gatedNorm (contact T ξ) Yinv) = c := by
        unfold Sec5_LocalGate.gateParameter
        exact (div_eq_iff (pow_ne_zero 2 hne')).mpr hc0.symm
      rw [hc']
      exact hBB
  · rintro ⟨hT, Y, hY, B, hB, hne, s, t, z, hBB⟩
    have hx : xCoord P' ≠ 0 := right_ne_zero_of_mul_eq_one hY
    refine ⟨hx, hT, fun _ _ => Y, B, fun _ _ => ?_, fun i j => hB i j, hne,
      Sec5_LocalGate.gateParameter (contact T ξ) (Sec5_LocalGate.gatedNorm (contact T ξ) B),
      s, t, z, ?_, hBB⟩
    · rw [rho]; exact eq_inv_of_mul_eq_one_left hY
    · unfold Sec5_LocalGate.gateParameter
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hne)

variable {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb K.carrier E.F)

omit [CharZero E.F] [Module.Finite ℚ E.F] in
theorem enc_one_eq_xCoord (p : E.points) : enc E.B p 1 = xCoord p := by
  rcases p with _ | ⟨x, y, h⟩ <;> rfl

theorem polyFn_aeval {k : Type*} [Field k] [Algebra ℚ k] {σ : Type*} (p : Polynomial ℚ)
    {f : (σ → k) → k} (hf : IsPolyFn f) : IsPolyFn (fun x => Polynomial.aeval (f x) p) := by
  simp only [Polynomial.aeval_eq_sum_range, Algebra.smul_def]
  exact Wave3_TubeAndGate.IsPolyFn.sum _ fun i _ => (IsPolyFn.const _).mul (hf.pow i)

/-- **`Test(ξ; ρ_E(P'))` is `K`-Diophantine** in the coordinates of `(ξ, P')`. -/
theorem oneTest_dioph (T : HeightTube K) :
    IsDiophantineOn (fun u : Unit ⊕ (Fin 3 × ιb) → K.carrier =>
      ∃ A : E.points, (∀ r, (pointCodingK E b).e A r = u (Sum.inr r)) ∧
        OneTest T (u (Sum.inl ())) A) := by
  classical
  let tb : Module.Basis (Fin (Module.finrank ℚ E.F)) K.carrier (EtaleTensor K E) :=
    Algebra.TensorProduct.basis K.carrier (Module.finBasis ℚ E.F)
  let σ := (Unit ⊕ (Fin 3 × ιb)) ⊕ Fin (Module.finrank ℚ E.F)
  have h1 : IsDiophantineOn (fun z : σ → K.carrier =>
      ∃ a : E.points, (pointCodingK E b).e a = fun r => z (Sum.inl (Sum.inr r))) :=
    (pointCodingK E b).im.reindex (fun r => (Sum.inl (Sum.inr r) : σ))
  have h2 : IsDiophantineOn (fun z : σ → K.carrier => T.inTube (z (Sum.inl (Sum.inl ())))) :=
    (isDiophantineOn_of_isDiophantine T.inTube_dioph).reindex
      (fun _ => (Sum.inl (Sum.inl ()) : σ))
  have hproj : IsPolyA b (fun z : σ → K.carrier =>
      project (ofCoords tb z (fun k => Sum.inr k) : EtaleTensor K E)) := by
    intro j
    have e : (fun z : σ → K.carrier =>
        b.repr (project (ofCoords tb z (fun k => Sum.inr k) : EtaleTensor K E)) j) =
        fun z => ∑ k, z (Sum.inr k) * b.repr (project (tb k)) j := by
      funext z
      simp only [ofCoords, Module.Basis.equivFun_symm_apply, map_sum, map_smul,
        Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [e]
    exact Wave3_TubeAndGate.IsPolyFn.sum _ fun k _ => (IsPolyFn.var _).mul (IsPolyFn.const _)
  have h3 : IsDiophantineOn (fun z : σ → K.carrier => ∀ j, b.repr
      (project (ofCoords tb z (fun k => Sum.inr k) : EtaleTensor K E) *
        b.equivFun.symm (fun k => z (Sum.inl (Sum.inr (1, k))))) j = b.repr 1 j) :=
    dio_forall fun j => dio_eq
      ((hproj.mul (IsPolyA.coords (fun k => (Sum.inl (Sum.inr (1, k)) : σ)))) j)
      (IsPolyFn.const _)
  have hd : IsPolyFn (fun z : σ → K.carrier =>
      14 * Polynomial.aeval (z (Sum.inl (Sum.inl ()))) T.contactPoly) :=
    (IsPolyFn.const 14).mul (polyFn_aeval T.contactPoly (IsPolyFn.var _))
  have h4 := gatedTest_isDiophantineOn (I := Unit) (J := Unit) tb hd (fun _ _ k => Sum.inr k)
  refine (IsDiophantineOn.exists_tuple (h1.and (h2.and (h3.and h4)))).congr fun u => ?_
  constructor
  · rintro ⟨y, ⟨a, ha⟩, hT, hY, hG⟩
    refine ⟨a, fun r => congrFun ha r, (oneTest_iff T _ a).mpr ⟨hT, _, ?_, hG⟩⟩
    have hx : xCoord a = b.equivFun.symm (fun k => u (Sum.inr (1, k))) := by
      rw [← enc_one_eq_xCoord, LinearEquiv.eq_symm_apply]
      funext k
      exact congrFun ha (1, k)
    rw [hx]
    exact b.repr.injective (Finsupp.ext fun j => hY j)
  · rintro ⟨a, ha, hA⟩
    obtain ⟨hT, Y, hY, hG⟩ := (oneTest_iff T _ a).mp hA
    have hYc : (ofCoords tb (Sum.elim u (fun k => tb.repr Y k)) (fun k => Sum.inr k) :
        EtaleTensor K E) = Y := by
      simp only [ofCoords, Sum.elim_inr]
      exact tb.equivFun.symm_apply_apply Y
    have hx : xCoord a = b.equivFun.symm (fun k => u (Sum.inr (1, k))) := by
      rw [← enc_one_eq_xCoord, LinearEquiv.eq_symm_apply]
      funext k
      exact ha (1, k)
    refine ⟨fun k => tb.repr Y k, ⟨a, funext fun r => ha r⟩, hT, fun j => ?_, ?_⟩
    · simp only [Sum.elim_inl]
      rw [hYc, ← hx, hY]
    · simp only [hYc]
      exact hG

end OneTest

section LocalGate

variable {K : Type} [Field K] [NumberField K]

theorem vw_neg (w : External.Place K) (x : K) : vw K w (-x) = vw K w x := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 : vw K w (-1 : K) = 0 := by
    have := vw_mul w (show (-1 : K) ≠ 0 by norm_num) (show (-1 : K) ≠ 0 by norm_num)
    norm_num [vw_one] at this
    omega
  rw [show -x = (-1 : K) * x by ring, vw_mul w (by norm_num) hx, h1, zero_add]

/-- The additive valuation at a finite place, as an `IntValuation`. -/
noncomputable def vwIntValuation (w : External.Place K) :
    Sec5_GatedNormSoundness.IntValuation K where
  v := vw K w
  v_zero := vw_zero w
  v_one := vw_one w
  v_mul := fun hx hy => vw_mul w hx hy
  v_inv := fun hx => vw_inv w hx
  v_neg := vw_neg w
  v_add_eq_min := by
    intro x y hx hy hne
    have hny : -y ≠ 0 := neg_ne_zero.mpr hy
    rcases lt_or_gt_of_ne hne with h | h
    · have := vw_sub_of_lt w hx hny (by rw [vw_neg]; exact h)
      rw [sub_neg_eq_add] at this
      rw [this, min_eq_left h.le]
    · have := vw_sub_of_gt w hx hny (by rw [vw_neg]; exact h)
      rw [sub_neg_eq_add, vw_neg] at this
      rw [this, min_eq_right h.le]

/-- **The BB local obstruction at one place, in norm form.** -/
theorem gate_forces_norm_val {A : Type} [CommRing A] [Algebra K A] [Module.Free K A]
    [Module.Finite K A] (w : External.Place K) (D : K) (Y : A)
    (hpos : 0 < vw K w D) (hodd : Odd (vw K w D)) (h2 : vw K w (2 : K) = 0)
    (hG : Wave3_TubeAndGate.GatedTest D (fun (_ _ : Unit) => Y)) :
    Algebra.norm K (algebraMap K A D + Y ^ 2) ≠ 0 ∧
      ((Module.finrank K A : ℤ) - 1) * vw K w D <
        vw K w (Algebra.norm K (algebraMap K A D + Y ^ 2)) := by
  obtain ⟨B, hB, -, s, t, z, hBB⟩ := hG
  have hB0 : (algebraMap K A D + Y ^ 2) * B () () = 1 := hB () ()
  have hN : Algebra.norm K (algebraMap K A D + Y ^ 2) * Algebra.norm K (B () ()) = 1 := by
    rw [← map_mul, hB0, map_one]
  have hNm : Algebra.norm K (algebraMap K A D + Y ^ 2) ≠ 0 := left_ne_zero_of_mul_eq_one hN
  have hD : D ≠ 0 := by
    rintro rfl
    simp at hpos
  have hu : Sec5_LocalGate.gatedNorm D B =
      D ^ Module.finrank K A * (Algebra.norm K (algebraMap K A D + Y ^ 2))⁻¹ := by
    unfold Sec5_LocalGate.gatedNorm Sec5_LocalGate.gateComplement
    simp only [Finset.univ_unique, Finset.prod_singleton, sub_sub_cancel, map_mul,
      Algebra.norm_algebraMap]
    rw [eq_inv_of_mul_eq_one_right hN]
  refine ⟨hNm, ?_⟩
  by_contra hle
  rw [not_lt] at hle
  have hvu : vw K w (Sec5_LocalGate.gatedNorm D B) =
      (Module.finrank K A : ℤ) * vw K w D -
        vw K w (Algebra.norm K (algebraMap K A D + Y ^ 2)) := by
    rw [hu, vw_mul w (pow_ne_zero _ hD) (inv_ne_zero hNm), vw_inv w hNm]
    have hpow : vw K w (D ^ Module.finrank K A) = (Module.finrank K A : ℤ) * vw K w D :=
      Sec5_GatedNormSoundness.val_pow (vwIntValuation w) hD (Module.finrank K A)
    rw [hpow]
    ring
  exact Sec5_GatedNormSoundness.no_local_rational_solution (vwIntValuation w) D
    (Sec5_LocalGate.gatedNorm D B) (vw K w D) rfl hpos hodd
    (Or.inr (by change vw K w D ≤ vw K w _; rw [hvu]; linarith)) h2 two_ne_zero hD
    (Sec5_LocalGate.gateParameter D (Sec5_LocalGate.gatedNorm D B)) rfl s t z hBB

end LocalGate

section Soundness

variable {K : Type} [Field K] [NumberField K]

theorem one_le_prod_normW (s : Finset (External.Place K)) : (1 : ℝ) ≤ ∏ w ∈ s, normW K w := by
  calc (1 : ℝ) = ∏ _w ∈ s, (1 : ℝ) := by simp
    _ ≤ ∏ w ∈ s, normW K w :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun w _ => one_le_normW w)

/-- The odd-contact norm is bounded by the norms of an enlarged bad set times the norms of
the odd-contact places outside it. -/
theorem genuineOddContactNorm_le (bad S' Tw : Finset (External.Place K)) (y : K)
    (hdisj : Disjoint S' Tw)
    (hTw : ∀ w : External.Place K, w ∉ S' → 0 < vw K w y → Odd (vw K w y) → w ∈ Tw) :
    genuineOddContactNorm K bad y ≤ (∏ w ∈ S', normW K w) * ∏ w ∈ Tw, normW K w := by
  classical
  by_cases h0 : y = 0
  · have h1 : genuineOddContactNorm K bad y = 1 := by simp [genuineOddContactNorm, h0]
    rw [h1]
    exact one_le_mul_of_one_le_of_one_le (one_le_prod_normW S') (one_le_prod_normW Tw)
  · rw [genuineOddContactNorm_eq bad h0, ← Finset.prod_union hdisj]
    rw [finprod_eq_prod_of_mulSupport_subset (s := S' ∪ Tw)]
    · refine Finset.prod_le_prod₀ (fun w _ => ?_) (fun w _ => ?_)
      · split_ifs
        · exact zero_le_one.trans (one_le_normW w)
        · exact zero_le_one
      · split_ifs
        · exact le_rfl
        · exact one_le_normW w
    · intro w hw
      rw [Function.mem_mulSupport] at hw
      by_cases hc : w ∉ bad ∧ 0 < vw K w y ∧ Odd (vw K w y)
      · by_cases hS : w ∈ S'
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hS)
        · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (hTw w hS hc.2.1 hc.2.2))
      · exact absurd (ite_eq_right_iff.mpr fun h => absurd h hc) hw

variable {E : MarkedCarrier (ofNumberField K)} [NumberField E.F]

/-- **Atomic local input at `K_w ⊗_ℚ F` (the determinant-norm decomposition).**
Outside the finite set `S`, if `v_w(D)` is positive and odd and the global determinant norm
`N_{𝒜/K}(D + Y²)`, `𝒜 = K ⊗_ℚ F`, has `w`-order exceeding `([F:ℚ] - 1) v_w(D)`, then some place
`v` of `F` above the residue characteristic of `w` has `ord_v(π(Y)) > 0` for the
multiplication projection `π : K ⊗_ℚ F → F`.

This is the local computation `N_{𝒜/K} = ∏_l N_{L_l/K_w}` on `K_w ⊗_ℚ F = ∏_l L_l` at the
places `w` unramified in every `L_l`: each factor `D + Y_l²` has order `≤ v_w(D)` (parity), so
the inequality forces order `> 0` at every component, in particular at `F_v`. -/
def LocalNormGate (E : MarkedCarrier (ofNumberField K)) [NumberField E.F]
    (S : Finset (External.Place K)) : Prop :=
  ∀ w : External.Place K, w ∉ S → ∀ (D : K) (Y : K ⊗[ℚ] E.F),
    0 < vw K w D → Odd (vw K w D) →
    project (K := ofNumberField K) (E := E) Y ≠ 0 →
    Algebra.norm K (algebraMap K (K ⊗[ℚ] E.F) D + Y ^ 2) ≠ 0 →
    ((Module.finrank ℚ E.F : ℤ) - 1) * vw K w D <
      vw K w (Algebra.norm K (algebraMap K (K ⊗[ℚ] E.F) D + Y ^ 2)) →
    ∃ v : External.Place E.F, (∀ p : ℕ, (p : 𝓞 K) ∈ w.asIdeal → (p : 𝓞 E.F) ∈ v.asIdeal) ∧
      0 < ord v (project (K := ofNumberField K) (E := E) Y)

/-- **§7.1 height soundness of the one-input test**, from the height tube, the BB local
obstruction and the atomic local input `LocalNormGate`. -/
theorem oneTest_sound (T : HeightTube (ofNumberField K)) (S : Finset (External.Place K))
    (hS : LocalNormGate E S) :
    ∃ CH κ : ℝ, 0 ≤ CH ∧ 0 ≤ κ ∧ ∀ (ξ : K) (P' : E.points), P' ≠ 0 → OneTest T ξ P' →
      ∃ (Tw : Finset (External.Place K)) (L : Finset ℕ), (∀ p ∈ L, p.Prime) ∧
        (∀ w ∈ Tw, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal) ∧
        (∀ p ∈ L, ∃ v : External.Place E.F, (p : 𝓞 E.F) ∈ v.asIdeal ∧ 0 < ord v (rho P')) ∧
        genuineWeilHeight K ξ ≤ CH * ((∏ w ∈ Tw, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ := by
  classical
  have h14 : (14 : ℕ) ≠ 0 := by norm_num
  have hfin14 := finite_liesAbove (K := K) h14
  let bad : Finset (External.Place K) := T.badPlaces
  let S' : Finset (External.Place K) := S ∪ bad ∪ hfin14.toFinset
  choose pf hpf using fun w : External.Place K => exists_prime_liesAbove w
  have hpfmem : ∀ w : External.Place K, ((pf w : ℕ) : 𝓞 K) ∈ w.asIdeal := by
    intro w
    have h := (hpf w).2
    unfold LiesAbove at h
    rwa [Int.cast_natCast] at h
  have hS'0 : (0 : ℝ) ≤ ∏ w ∈ S', normW K w := zero_le_one.trans (one_le_prod_normW S')
  refine ⟨T.C_H * (∏ w ∈ S', normW K w) ^ T.kappa, T.kappa,
    mul_nonneg T.C_H_pos.le (Real.rpow_nonneg hS'0 _), T.kappa_pos.le, ?_⟩
  intro ξ P' _ hTest
  obtain ⟨hT, Y, hY, hG⟩ := (oneTest_iff T ξ P').mp hTest
  have hfin : {w : External.Place K | 0 < vw K w (Polynomial.aeval ξ T.contactPoly)}.Finite := by
    by_cases h0 : Polynomial.aeval ξ T.contactPoly = 0
    · rw [h0]; simp
    · exact finite_setOf_vw_pos h0
  let Tw : Finset (External.Place K) := hfin.toFinset.filter
    (fun w => w ∉ S' ∧ Odd (vw K w (Polynomial.aeval ξ T.contactPoly)))
  have hTwmem : ∀ w : External.Place K, w ∈ Tw ↔ 0 < vw K w (Polynomial.aeval ξ T.contactPoly) ∧
      w ∉ S' ∧ Odd (vw K w (Polynomial.aeval ξ T.contactPoly)) := by
    intro w
    simp only [Tw, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨Tw, Tw.image pf, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hp
    exact (hpf w).1
  · intro w hw
    exact ⟨pf w, Finset.mem_image_of_mem _ hw, hpfmem w⟩
  · intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hwpos, hwS', hwodd⟩ := (hTwmem w).mp hw
    have hwS : w ∉ S := fun h => hwS' (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hw14 : ¬ LiesAbove w 14 := fun h =>
      hwS' (Finset.mem_union_right _ (hfin14.mem_toFinset.mpr h))
    have hy0 : Polynomial.aeval ξ T.contactPoly ≠ 0 := by
      intro h
      rw [h, vw_zero] at hwpos
      exact lt_irrefl _ hwpos
    have h14v : vw K w (14 : K) = 0 := by
      have := vw_eq_zero_of_not_mem w (r := (14 : 𝓞 K)) (by
        intro h
        apply hw14
        unfold LiesAbove
        exact_mod_cast h)
      have e : algebraMap (𝓞 K) K 14 = 14 := map_ofNat _ 14
      rwa [e] at this
    have h2v : vw K w (2 : K) = 0 := by
      have := vw_eq_zero_of_not_mem w (r := (2 : 𝓞 K)) (by
        intro h
        apply hw14
        unfold LiesAbove
        have h' : (2 : 𝓞 K) * 7 ∈ w.asIdeal := Ideal.mul_mem_right _ _ h
        have e : (((14 : ℕ) : ℤ) : 𝓞 K) = 2 * 7 := by norm_num
        rw [e]
        exact h')
      have e : algebraMap (𝓞 K) K 2 = 2 := map_ofNat _ 2
      rwa [e] at this
    have hDv : vw K w (contact T ξ) = vw K w (Polynomial.aeval ξ T.contactPoly) := by
      change vw K w (14 * Polynomial.aeval ξ T.contactPoly) = _
      rw [vw_mul w (by norm_num) hy0, h14v, zero_add]
    have hposD : 0 < vw K w (contact T ξ) := by rw [hDv]; exact hwpos
    have hoddD : Odd (vw K w (contact T ξ)) := by rw [hDv]; exact hwodd
    have hG' : Wave3_TubeAndGate.GatedTest (K := K) (A := K ⊗[ℚ] E.F) (contact T ξ)
        (fun (_ _ : Unit) => Y) := hG
    obtain ⟨hNm, hlt⟩ := gate_forces_norm_val (A := K ⊗[ℚ] E.F) w (contact T ξ) Y
      hposD hoddD h2v hG'
    rw [Module.finrank_baseChange] at hlt
    have hYne : project Y ≠ 0 := left_ne_zero_of_mul_eq_one hY
    obtain ⟨v, hv, hord⟩ := hS w hwS (contact T ξ) Y hposD hoddD hYne hNm hlt
    refine ⟨v, hv _ (hpfmem w), ?_⟩
    have hρ : project Y = rho P' := by
      rw [rho]; exact eq_inv_of_mul_eq_one_left hY
    rwa [hρ] at hord
  · have hb : genuineWeilHeight K ξ ≤
        T.C_H * (genuineOddContactNorm K bad (Polynomial.aeval ξ T.contactPoly)) ^ T.kappa :=
      T.height_bound ξ hT
    have hdisj : Disjoint S' Tw := Finset.disjoint_left.mpr fun w hw hw' =>
      ((hTwmem w).mp hw').2.1 hw
    have hM := genuineOddContactNorm_le bad S' Tw (Polynomial.aeval ξ T.contactPoly) hdisj
      (fun w h1 h2 h3 => (hTwmem w).mpr ⟨h2, h1, h3⟩)
    have hM0 : (0 : ℝ) ≤ genuineOddContactNorm K bad (Polynomial.aeval ξ T.contactPoly) :=
      zero_le_one.trans (Sec4_TubeArithmetic.one_le_genuineOddContactNorm _ _)
    have hTw0 : (0 : ℝ) ≤ ∏ w ∈ Tw, normW K w := zero_le_one.trans (one_le_prod_normW Tw)
    calc genuineWeilHeight K ξ
        ≤ T.C_H * (genuineOddContactNorm K bad (Polynomial.aeval ξ T.contactPoly)) ^ T.kappa := hb
      _ ≤ T.C_H * ((∏ w ∈ S', normW K w) * ∏ w ∈ Tw, normW K w) ^ T.kappa :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM0 hM T.kappa_pos.le) T.C_H_pos.le
      _ = T.C_H * (∏ w ∈ S', normW K w) ^ T.kappa *
            ((∏ w ∈ Tw, w.asIdeal.absNorm : ℕ) : ℝ) ^ T.kappa := by
          rw [Real.mul_rpow hS'0 hTw0, mul_assoc, Nat.cast_prod]
          rfl

/-- **The minimal completeness condition** (the `test_complete` field of `RecognitionInputs`,
Proposition 5.4 on a finite-index subgroup): for every integer `n` there are a shift `ξ₀` and a
modulus `M ≠ 0` such that `ξ₀` and `ξ₀ + n` both pass the one-input test at every nonzero
multiple `[a]P`, `M ∣ a`. -/
def OneTestComplete (T : HeightTube (ofNumberField K)) (P : E.points) : Prop :=
  ∀ n : ℤ, ∃ (ξ0 : K) (M : ℤ), M ≠ 0 ∧ ∀ a : ℤ, M ∣ a → a ≠ 0 →
    OneTest T ξ0 (a • P) ∧ OneTest T (ξ0 + (n : K)) (a • P)

/-- **The fields `Test, test_dioph, CH, κ, CH_nonneg, κ_nonneg, test_sound, test_complete` of
`Wave5_RecognitionElimination.RecognitionInputs`**, with `Test := OneTest T`: the Diophantine
presentation and the §7.1 soundness are proved; soundness uses the atomic local input
`LocalNormGate`, and completeness is exactly `OneTestComplete`. -/
theorem recognition_test_fields {ιb : Type*} [Fintype ιb]
    (b : Module.Basis ιb (ofNumberField K).carrier E.F) (T : HeightTube (ofNumberField K))
    (S : Finset (External.Place K)) (hS : LocalNormGate E S) (P : E.points)
    (hc : OneTestComplete T P) :
    ∃ (Test : K → E.points → Prop) (CH κ : ℝ),
      IsDiophantineOn (fun u : Unit ⊕ (Fin 3 × ιb) → (ofNumberField K).carrier =>
        ∃ A : E.points, (∀ r, (pointCodingK E b).e A r = u (Sum.inr r)) ∧
          Test (u (Sum.inl ())) A) ∧
      0 ≤ CH ∧ 0 ≤ κ ∧
      (∀ (ξ : K) (P' : E.points), P' ≠ 0 → Test ξ P' →
        ∃ (Tw : Finset (External.Place K)) (L : Finset ℕ), (∀ p ∈ L, p.Prime) ∧
          (∀ w ∈ Tw, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal) ∧
          (∀ p ∈ L, ∃ v : External.Place E.F, (p : 𝓞 E.F) ∈ v.asIdeal ∧
            0 < ord v (rho P')) ∧
          genuineWeilHeight K ξ ≤ CH * ((∏ w ∈ Tw, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ) ∧
      (∀ n : ℤ, ∃ (ξ0 : K) (M : ℤ), M ≠ 0 ∧ ∀ a : ℤ, M ∣ a → a ≠ 0 →
        Test ξ0 (a • P) ∧ Test (ξ0 + (n : K)) (a • P)) := by
  obtain ⟨CH, κ, h1, h2, h3⟩ := oneTest_sound (E := E) T S hS
  exact ⟨OneTest T, CH, κ, oneTest_dioph b T, h1, h2, h3, hc⟩

end Soundness

end PartB

/-! ## Part C. Soundness of the squaring relation on curve points -/

section PartC

open scoped TensorProduct
open WeierstrassCurve WeierstrassCurve.Affine
open TotallyRealH10 TotallyRealH10.External
open TotallyRealH10.Sec6_EllipticDiophantine TotallyRealH10.Sec6_MarkedSquaring
open TotallyRealH10.Wave3_CarrierAndFrobenius (ofNumberField)
open TotallyRealH10.Wave3_FormalLogAndHeight (eisSmul eisScale cm cm_some
  delta_eq_zero_of_neronTate_and_mahler one_le_eisensteinNorm)
open TotallyRealH10.Wave3_SquaringAndRecognition (commonShiftOffsets)
open TotallyRealH10.Sec2_MarkedCurvePoints (model)
open TotallyRealH10.Sec2_SelmerLinearAlgebra (eisensteinNorm eisensteinNorm_nonneg)
open TotallyRealH10.Sec7_NumberFieldRecognition (weilHeight_sub_le)

variable {K : Type} [Field K] [NumberField K] {E : MarkedCarrier (ofNumberField K)}
  [NumberField E.F]

/-- The CM-coordinates clause of `ConcreteCMRankOne`: `Q = [ζ]P`. -/
def CMCompatible (P Q : E.points) : Prop :=
  ∀ a b : ℤ, E.CMCoordinates (a • P + b • Q) ((-b) • P + (a - b) • Q)

omit [NumberField E.F] in
open Classical in
/-- A CM-compatible basis has `Q = [ζ]P` for the CM endomorphism of the Mathlib point group. -/
theorem eq_cm_of_cmCompatible (hζ : E.zeta ^ 2 + E.zeta + 1 = 0) {P Q : E.points}
    (hCM : CMCompatible P Q) : Q = (cm E.B E.zeta hζ P : E.points) := by
  have h := hCM 1 0
  simp only [one_smul, zero_smul, add_zero, neg_zero, sub_zero, zero_add] at h
  rcases P with _ | ⟨x, y, hxy⟩ <;> rcases Q with _ | ⟨x', y', hxy'⟩
  · exact (map_zero (cm E.B E.zeta hζ)).symm
  · exact h.elim
  · exact h.elim
  · obtain ⟨hx, hy⟩ := h
    obtain ⟨h', hcm⟩ := cm_some E.B E.zeta hζ x y hxy
    subst hx hy
    exact hcm.symm

/-- The multiplication projection of `MahlerLiftGenuine` is the one of `Sec6_MarkedSquaring`. -/
theorem piMul_eq_liftEquiv {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (Xl : K ⊗[ℚ] F) :
    MahlerLiftGenuine.piMul K F Xl = AlgHom.liftEquiv ℚ K F F (AlgHom.id ℚ F) Xl := by
  have h : MahlerLiftGenuine.piMul K F = AlgHom.liftEquiv ℚ K F F (AlgHom.id ℚ F) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp [Algebra.smul_def]
  rw [h]

theorem nsmul_zsmul_add {G : Type*} [AddCommGroup G] (M : ℕ) (a b : ℤ) (P Q : G) :
    M • (a • P + b • Q) = ((M : ℤ) * a) • P + ((M : ℤ) * b) • Q := by
  rw [smul_add, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul]

/-- **The residual norm-descent input of Theorem 6.2.** For `z ≠ 0`, `w ≠ z²`, every `ξ` passing the
single-shift test for `(P, [z]P, [w]P)` has odd-contact norm `M(ξ)^κ ≤ C (N(z) + N(w))`.
(The gate soundness at the odd-contact places of `G(ξ)` — `K_w ⊗_ℚ F` — together with the
truncated formal logarithms in the kernel of reduction.) -/
def NormDescent (T : HeightTube (ofNumberField K)) (e : ℕ) (P Q : E.points) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z w : EisensteinInt, z ≠ 0 → w ≠ z ^ 2 → ∀ ξ : K,
    SqTest e ![P, phi P Q z, phi P Q w] T ξ →
      genuineOddContactNorm K T.badPlaces (Polynomial.aeval ξ T.contactPoly) ^ T.kappa ≤
        C * ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ))

/-- A point passing the single-shift test lies in the tube, hence satisfies its height bound. -/
theorem height_le_of_sqTest (T : HeightTube (ofNumberField K)) (e : ℕ) (P3 : Fin 3 → E.points)
    (ξ : K) (h : SqTest e P3 T ξ) :
    genuineWeilHeight K ξ ≤ T.C_H *
      genuineOddContactNorm K T.badPlaces (Polynomial.aeval ξ T.contactPoly) ^ T.kappa := by
  obtain ⟨-, U, -, -, hT, -⟩ := h
  exact T.height_bound ξ hT

/-- `h(c) ≤ h(ξ + c) + h(ξ) + log 2`. -/
theorem weilHeight_le_of_add (ξ c : K) :
    genuineWeilHeight K c ≤ genuineWeilHeight K (ξ + c) + genuineWeilHeight K ξ + Real.log 2 := by
  have := weilHeight_sub_le (ξ + c) ξ
  rwa [add_sub_cancel_left] at this

/-- `h(1) = 0`. -/
theorem genuineWeilHeight_one : genuineWeilHeight K (1 : K) = 0 := by
  simp [genuineWeilHeight]

open Classical in
/-- **Soundness of `Sq` on actual curve points (Theorem 6.2, `sound` field).**
From the tube height bound, the Mahler/Landau lift bound (Lemma 5.1) and the Néron–Tate
height contradiction (`delta_eq_zero_of_neronTate_and_mahler`), the only remaining input is
the norm descent `NormDescent T e P Q`. -/
theorem sq_sound_of_normDescent (X : ExternalInputs) (T : HeightTube (ofNumberField K)) (e : ℕ)
    (P Q : E.points) (hζ : E.zeta ^ 2 + E.zeta + 1 = 0)
    (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (hCM : CMCompatible P Q) (hD : NormDescent T e P Q) :
    ∃ M0 : ℕ, 0 < M0 ∧ ∀ z w : EisensteinInt, z ≠ 0 →
      Sq T e M0 P (phi P Q z) (phi P Q w) → w = z ^ 2 := by
  let _ : Algebra K E.F := E.algKF
  have hQ : Q = (cm E.B E.zeta hζ P : E.points) := eq_cm_of_cmCompatible hζ hCM
  have hP : ∀ n : ℕ, 0 < n → n • P ≠ 0 := by
    intro n hn h0
    have := @hinj ((n : ℤ), 0) (0, 0) (by simpa using h0)
    simp only [Prod.mk.injEq, Nat.cast_eq_zero, and_true] at this
    omega
  obtain ⟨C, hC0, hC⟩ := hD
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogm : (0 : ℝ) ≤ Real.log ((Module.finrank ℚ E.F : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (Module.finrank ℚ E.F) : (0 : ℝ) ≤ _)])
  have hB0 : (0 : ℝ) ≤ 2 * (T.C_H * C) + Real.log 2 := by
    have := mul_nonneg T.C_H_pos.le hC0
    linarith
  have hCH' : (0 : ℝ) ≤ ((Module.finrank ℚ E.F : ℝ) + 1) * (2 * (T.C_H * C) + Real.log 2) +
      (1 / 2) * Real.log ((Module.finrank ℚ E.F : ℝ) + 1) := by
    have hm : (0 : ℝ) ≤ (Module.finrank ℚ E.F : ℝ) + 1 := by positivity
    have := mul_nonneg hm hB0
    linarith
  obtain ⟨M0, hM0, hmain⟩ := delta_eq_zero_of_neronTate_and_mahler (K := K) X E.B E.zeta
    E.B_ne_zero hζ (P : (model E.B).toAffine.Point) hP _ hCH'
  refine ⟨M0, hM0, fun z w hz hSq => ?_⟩
  by_contra hne
  have hN1 : (1 : ℝ) ≤ (eisensteinNorm z : ℝ) := by exact_mod_cast one_le_eisensteinNorm hz
  have hNw : (0 : ℝ) ≤ (eisensteinNorm w : ℝ) := by exact_mod_cast eisensteinNorm_nonneg w
  have hΔ1 : (1 : ℝ) ≤ (eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ) := by linarith
  have habs : |(eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ)| =
      (eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ) := abs_of_pos (by linarith)
  have hzero := hmain w z ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ)) hz
    (by rw [habs]; linarith) ?_
  · linarith
  intro _ z' hz' x y h hpt
  rw [habs]
  rcases hSq with ⟨h1, -⟩ | ⟨-, -, -, -, Xs, hX, ξ, hξ, hall⟩
  · exfalso
    apply hz
    have h1' : z.re • P + z.im • Q = 0 := h1
    have := @hinj (z.re, z.im) (0, 0) (by simpa using h1')
    simp only [Prod.mk.injEq] at this
    exact EisensteinInt.ext this.1 this.2
  have hsm : ∀ u : EisensteinInt, (M0 • phi P Q u : E.points) =
      eisSmul E.B E.zeta hζ (eisScale M0 u) P := by
    intro u
    rw [hQ]
    exact nsmul_zsmul_add M0 u.re u.im P _
  have hj : ∃ j : Fin 2,
      xCoord (M0 • (![phi P Q z, phi P Q w] : Fin 2 → E.points) j) = x := by
    rcases hz' with rfl | rfl
    · refine ⟨1, ?_⟩
      change xCoord (M0 • phi P Q z') = x
      rw [hsm z', hpt]
      rfl
    · refine ⟨0, ?_⟩
      change xCoord (M0 • phi P Q z') = x
      rw [hsm z', hpt]
      rfl
  obtain ⟨j, hjx⟩ := hj
  refine ⟨Xs j, ?_, ?_⟩
  · exact (piMul_eq_liftEquiv (K := K) (F := E.F) (Xs j)).trans ((hX j).trans hjx)
  have hbound : ∀ ξ' : K, SqTest e ![P, phi P Q z, phi P Q w] T ξ' →
      genuineWeilHeight K ξ' ≤
        T.C_H * C * ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ)) := by
    intro ξ' h'
    calc genuineWeilHeight K ξ' ≤ T.C_H * genuineOddContactNorm K T.badPlaces
          (Polynomial.aeval ξ' T.contactPoly) ^ T.kappa := height_le_of_sqTest T e _ ξ' h'
      _ ≤ T.C_H * (C * ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ))) :=
          mul_le_mul_of_nonneg_left (hC z w hz hne ξ' h') T.C_H_pos.le
      _ = _ := by ring
  have hdeg : (Algebra.lmul K (K ⊗[ℚ] E.F) (Xs j)).charpoly.natDegree =
      Module.finrank ℚ E.F := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_baseChange]
  have hcoeff : ∀ i : Fin ((Algebra.lmul K (K ⊗[ℚ] E.F) (Xs j)).charpoly.natDegree + 1),
      genuineWeilHeight K ((Algebra.lmul K (K ⊗[ℚ] E.F) (Xs j)).charpoly.coeff i) ≤
        (2 * (T.C_H * C) + Real.log 2) *
          ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ)) := by
    intro i
    have hpos : (0 : ℝ) ≤ (2 * (T.C_H * C) + Real.log 2) *
        ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ)) := mul_nonneg hB0 (by linarith)
    by_cases hi : (i : ℕ) < Module.finrank ℚ E.F
    · have hc : (Algebra.lmul K (K ⊗[ℚ] E.F) (Xs j)).charpoly.coeff i =
          nonleadingCoefficient (K := ofNumberField K) (E := E) (Xs j) ⟨i, hi⟩ := rfl
      rw [hc]
      have h1 : genuineWeilHeight K
          (ξ + nonleadingCoefficient (K := ofNumberField K) (E := E) (Xs j) ⟨i, hi⟩) ≤
          T.C_H * C * ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ)) :=
        hbound _ (hall j ⟨i, hi⟩)
      have h2 : genuineWeilHeight K ξ ≤
          T.C_H * C * ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ)) := hbound _ hξ
      have h3 : genuineWeilHeight K
          (nonleadingCoefficient (K := ofNumberField K) (E := E) (Xs j) ⟨i, hi⟩) ≤
          genuineWeilHeight K
            (ξ + nonleadingCoefficient (K := ofNumberField K) (E := E) (Xs j) ⟨i, hi⟩) +
          genuineWeilHeight K ξ + Real.log 2 := weilHeight_le_of_add (K := K) ξ _
      have h4 : Real.log 2 ≤
          Real.log 2 * ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ)) :=
        le_mul_of_one_le_right hlog2 hΔ1
      calc _ ≤ T.C_H * C * ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ)) +
            T.C_H * C * ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ)) +
            Real.log 2 * ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ)) := by linarith
        _ = _ := by ring
    · have hi' : (i : ℕ) = (Algebra.lmul K (K ⊗[ℚ] E.F) (Xs j)).charpoly.natDegree := by
        have := i.isLt
        omega
      rw [hi', (LinearMap.charpoly_monic _).coeff_natDegree, genuineWeilHeight_one]
      exact hpos
  have hsum := (MahlerLiftGenuine.genuineProjHeight_le_sum (K := K)
    (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] E.F) (Xs j)).charpoly.natDegree + 1) =>
      (Algebra.lmul K (K ⊗[ℚ] E.F) (Xs j)).charpoly.coeff i)).trans
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => hcoeff i)
  have hcard : ((Finset.univ : Finset (Fin
      ((Algebra.lmul K (K ⊗[ℚ] E.F) (Xs j)).charpoly.natDegree + 1))).card : ℝ) =
      (Module.finrank ℚ E.F : ℝ) + 1 := by
    rw [Finset.card_univ, Fintype.card_fin, hdeg]
    push_cast
    rfl
  rw [nsmul_eq_mul, hcard] at hsum
  have hlogΔ : (1 / 2) * Real.log ((Module.finrank ℚ E.F : ℝ) + 1) ≤
      (1 / 2) * Real.log ((Module.finrank ℚ E.F : ℝ) + 1) *
        ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ)) :=
    le_mul_of_one_le_right (by positivity) hΔ1
  calc _ ≤ ((Module.finrank ℚ E.F : ℝ) + 1) * ((2 * (T.C_H * C) + Real.log 2) *
          ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ))) +
        (1 / 2) * Real.log ((Module.finrank ℚ E.F : ℝ) + 1) *
          ((eisensteinNorm z : ℝ) + (eisensteinNorm w : ℝ)) := add_le_add hsum hlogΔ
    _ = _ := by ring

/-- **The arithmetic fields of `TubeGateSquaringPremise` (the body of
`Wave5_TubeGateElimination.TubeGateArithmetic`)** from the norm descent and the §5 common-shift
completeness at every scale `M₀`. -/
theorem tubeGateArithmetic_of_normDescent (X : ExternalInputs) (T : HeightTube (ofNumberField K))
    (e : ℕ) (P Q : E.points) (hζ : E.zeta ^ 2 + E.zeta + 1 = 0)
    (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (hCM : CMCompatible P Q) (hD : NormDescent T e P Q)
    (hshift : ∀ M0 : ℕ, 0 < M0 → ∀ z : EisensteinInt, z ≠ 0 → ∃ ξ : ℚ,
      ∀ a ∈ commonShiftOffsets E M0 (phi P Q z) (phi P Q (z ^ 2)),
        SqTest e ![P, phi P Q z, phi P Q (z ^ 2)] T (algebraMap ℚ K (ξ + a))) :
    ∃ (T' : HeightTube (ofNumberField K)) (e' M0 : ℕ),
      (∀ z w : EisensteinInt, z ≠ 0 → Sq T' e' M0 P (phi P Q z) (phi P Q w) → w = z ^ 2) ∧
        ∀ z : EisensteinInt, z ≠ 0 → ∃ ξ : ℚ,
          ∀ a ∈ commonShiftOffsets E M0 (phi P Q z) (phi P Q (z ^ 2)),
            SqTest e' ![P, phi P Q z, phi P Q (z ^ 2)] T' (algebraMap ℚ K (ξ + a)) := by
  obtain ⟨M0, hM0, hs⟩ := sq_sound_of_normDescent X T e P Q hζ hinj hCM hD
  exact ⟨T, e, M0, hs, hshift M0 hM0⟩

end PartC

/-! ## Axiom audit -/

#print axioms exists_sq_eq_of_norm_sub_lt
#print axioms daansSplit_neg_half_of_good
#print axioms liesAbove_of_daansRamified
#print axioms jaswalContacts_card
#print axioms pullbackPoly_natDegree_eq_eight
#print axioms prop_4_1_tube_strong
#print axioms daansTube_contains_large_rat
#print axioms exists_genuineHeightTube
#print axioms genuineHeightTube
#print axioms genuineHeightTube_spec
#print axioms oneTest_iff
#print axioms oneTest_dioph
#print axioms gate_forces_norm_val
#print axioms genuineOddContactNorm_le
#print axioms oneTest_sound
#print axioms recognition_test_fields
#print axioms eq_cm_of_cmCompatible
#print axioms piMul_eq_liftEquiv
#print axioms sq_sound_of_normDescent
#print axioms tubeGateArithmetic_of_normDescent

end TotallyRealH10.Wave6_GenuineHeightTubeAndTest
