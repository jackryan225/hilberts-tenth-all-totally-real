import TotallyRealH10.ExternalInputs
import TotallyRealH10.Sec4_ContactPullback
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Pulling back Jaswal's estimate over a number field

Jaswal's Theorems 1.6 and 10.2 concern the positive tube in the coordinate
`z`, with finite-place contact defined by `z - γ` and `1/z`. The lemmas below
transport that contact and the absolute Weil height to the manuscript's
coordinate `ξ`. The local argument works at every good finite place.
-/

namespace TotallyRealH10.Sec4_NumberFieldPullback

open scoped BigOperators
open IsDedekindDomain

section Valuation

variable {K : TotallyRealField} (hK : GenuineTotallyReal K)
include hK

/-- Multiplicativity in additive notation, for nonzero inputs. -/
theorem val_mul_of_ne_zero (w : K.Place) {x y : K.carrier} (hx : x ≠ 0) (hy : y ≠ 0) :
    K.val w (x * y) = K.val w x + K.val w y := by
  let _ := hK.isNumberField
  obtain ⟨e, _, _, hval, _⟩ := hK.placeEquiv
  have h := map_mul ((e w).valuation K.carrier) x y
  rw [hval w _ (mul_ne_zero hx hy), hval w _ hx, hval w _ hy, ← WithZero.coe_mul] at h
  have h' := congrArg Multiplicative.toAdd (WithZero.coe_injective h)
  change -(K.val w (x * y)) = -(K.val w x) + -(K.val w y) at h'
  omega

/-- Quotients subtract the signed valuations when numerator and denominator are nonzero. -/
theorem val_div_of_ne_zero (w : K.Place) {x y : K.carrier} (hx : x ≠ 0) (hy : y ≠ 0) :
    K.val w (x / y) = K.val w x - K.val w y := by
  have h := val_mul_of_ne_zero hK w (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  omega

theorem val_one (w : K.Place) : K.val w 1 = 0 := by
  simpa using val_mul_of_ne_zero hK w (one_ne_zero : (1 : K.carrier) ≠ 0) one_ne_zero

/-- The ultrametric equality for distinct signed valuations. -/
theorem val_sub_of_lt (w : K.Place) {x y : K.carrier}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : K.val w x < K.val w y) :
    K.val w (x - y) = K.val w x := by
  let _ := hK.isNumberField
  obtain ⟨e, _, _, hval, _⟩ := hK.placeEquiv
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hlt)
  have hvlt : (e w).valuation K.carrier y < (e w).valuation K.carrier x := by
    rw [hval w _ hy, hval w _ hx, WithZero.coe_lt_coe]
    change -(K.val w y) < -(K.val w x)
    omega
  have h := ((e w).valuation K.carrier).map_sub_eq_of_lt_left hvlt
  rw [hval w _ hxy, hval w _ hx] at h
  have h' := congrArg Multiplicative.toAdd (WithZero.coe_injective h)
  change -(K.val w (x - y)) = -(K.val w x) at h'
  omega

theorem val_sub_of_gt (w : K.Place) {x y : K.carrier}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : K.val w y < K.val w x) :
    K.val w (x - y) = K.val w y := by
  let _ := hK.isNumberField
  obtain ⟨e, _, _, hval, _⟩ := hK.placeEquiv
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hlt)
  have hvlt : (e w).valuation K.carrier x < (e w).valuation K.carrier y := by
    rw [hval w _ hx, hval w _ hy, WithZero.coe_lt_coe]
    change -(K.val w x) < -(K.val w y)
    omega
  have h := ((e w).valuation K.carrier).map_sub_eq_of_lt_right hvlt
  rw [hval w _ hxy, hval w _ hy] at h
  have h' := congrArg Multiplicative.toAdd (WithZero.coe_injective h)
  change -(K.val w (x - y)) = -(K.val w y) at h'
  omega

/-- The ultrametric inequality for a nonzero difference of nonzero inputs. -/
theorem min_le_val_sub (w : K.Place) {x y : K.carrier}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (K.val w x) (K.val w y) ≤ K.val w (x - y) := by
  let _ := hK.isNumberField
  obtain ⟨e, _, _, hval, _⟩ := hK.placeEquiv
  have h := ((e w).valuation K.carrier).map_sub x y
  rw [hval w _ hxy, hval w _ hx, hval w _ hy, le_max_iff, WithZero.coe_le_coe,
    WithZero.coe_le_coe] at h
  change -(K.val w (x - y)) ≤ -(K.val w x) ∨ -(K.val w (x - y)) ≤ -(K.val w y) at h
  omega

private theorem val_prod {ι : Type*} (w : K.Place) (s : Finset ι) (f : ι → K.carrier)
    (hne : ∀ i ∈ s, f i ≠ 0) :
    K.val w (∏ i ∈ s, f i) = ∑ i ∈ s, K.val w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_one hK]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hne i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      val_mul_of_ne_zero hK w (hne a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr hs), ih hs]

end Valuation

/-- The rational root associated with a finite contact of the source tube. -/
def contactRoot (Q γ : ℚ) : ℚ := Q / (γ - 1)

/-- The manuscript adds the root `-1` to the seven geometric pullback roots. -/
def pullbackRoots (Q : ℚ) (contacts : Finset ℚ) : Finset ℚ :=
  insert 0 (insert (-1) (contacts.image (contactRoot Q)))

/-- The monic pullback contact polynomial. -/
noncomputable def pullbackPoly (Q : ℚ) (contacts : Finset ℚ) : Polynomial ℚ :=
  ∏ θ ∈ pullbackRoots Q contacts, (Polynomial.X - Polynomial.C θ)

/-- The source coordinate in Jaswal's height theorem. -/
def sourceCoordinate {F : Type*} [Field F] (Q ξ : F) : F := 1 + Q / ξ

theorem sourceCoordinate_sub_contact {F : Type*} [Field F] [CharZero F]
    (Q γ : ℚ) (ξ : F) (hξ : ξ ≠ 0) (hγ : γ ≠ 1) :
    sourceCoordinate (Q : F) ξ - (γ : F) =
      (1 - (γ : F)) * (ξ - (contactRoot Q γ : F)) / ξ := by
  have hγ' : (γ : F) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hγ)
  simp only [sourceCoordinate, contactRoot, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
  field_simp [hξ, hγ']
  ring

/-- The order of an infinity contact equals the valuation of the inverse coordinate. -/
def SourceOddContact {K : TotallyRealField} (contacts : Finset ℚ)
    (w : K.Place) (z : K.carrier) : Prop :=
  (0 < K.val w z⁻¹ ∧ Odd (K.val w z⁻¹)) ∨
  ∃ γ ∈ contacts, 0 < K.val w (z - (γ : K.carrier)) ∧ Odd (K.val w (z - (γ : K.carrier)))

theorem eval_pullbackPoly {F : Type*} [Field F] [CharZero F]
    (Q : ℚ) (contacts : Finset ℚ) (ξ : F) :
    Polynomial.aeval ξ (pullbackPoly Q contacts) =
      ∏ θ ∈ pullbackRoots Q contacts, (ξ - (θ : F)) := by
  simp [pullbackPoly]

theorem pullbackPoly_monic (Q : ℚ) (contacts : Finset ℚ) : (pullbackPoly Q contacts).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun θ _ => Polynomial.monic_X_sub_C θ)

theorem pullbackPoly_natDegree (Q : ℚ) (contacts : Finset ℚ) :
    (pullbackPoly Q contacts).natDegree = (pullbackRoots Q contacts).card := by
  rw [pullbackPoly, Polynomial.natDegree_prod_of_monic _ _
    (fun θ _ => Polynomial.monic_X_sub_C θ)]
  simp

/-- Six distinct finite contacts in `(-1,1)` give eight distinct pullback roots. -/
theorem pullbackRoots_card (Q : ℚ) (contacts : Finset ℚ)
    (hQ : 7 ≤ Q) (hcard : contacts.card = 6)
    (hcontacts : ∀ γ ∈ contacts, -1 < γ ∧ γ < 1) :
    (pullbackRoots Q contacts).card = 8 := by
  have hroot : ∀ γ ∈ contacts, contactRoot Q γ < -1 := by
    intro γ hγ
    obtain ⟨hlo, hhi⟩ := hcontacts γ hγ
    have hp : 0 < 1 - γ := by linarith
    rw [contactRoot, show γ - 1 = -(1 - γ) by ring, div_neg, neg_lt_neg_iff]
    exact (lt_div_iff₀ hp).mpr (by linarith)
  have hinj : Set.InjOn (contactRoot Q) contacts := by
    intro a ha b hb hab
    have ha' : a - 1 ≠ 0 := by have := (hcontacts a ha).2; linarith
    have hb' : b - 1 ≠ 0 := by have := (hcontacts b hb).2; linarith
    have key := (div_eq_div_iff ha' hb').mp hab
    have := mul_left_cancel₀ (show Q ≠ 0 by linarith) key
    linarith
  have hneg : (-1 : ℚ) ∉ contacts.image (contactRoot Q) := by
    intro h
    obtain ⟨γ, hγ, heq⟩ := Finset.mem_image.mp h
    linarith [hroot γ hγ]
  have hzero : (0 : ℚ) ∉ insert (-1) (contacts.image (contactRoot Q)) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · norm_num at h
    · obtain ⟨γ, hγ, heq⟩ := Finset.mem_image.mp h
      linarith [hroot γ hγ]
  rw [pullbackRoots, Finset.card_insert_of_notMem hzero, Finset.card_insert_of_notMem hneg,
    Finset.card_image_of_injOn hinj, hcard]

theorem val_sourceCoordinate_sub_contact_of_unit
    {K : TotallyRealField} (hK : GenuineTotallyReal K)
    (w : K.Place) (Q γ : ℚ) {ξ : K.carrier}
    (hξ : ξ ≠ 0) (hξu : K.val w ξ = 0)
    (hγ : γ ≠ 1)
    (hγu : K.val w ((1 : K.carrier) - (γ : K.carrier)) = 0)
    (hroot : ξ - (contactRoot Q γ : K.carrier) ≠ 0) :
    K.val w (sourceCoordinate (Q : K.carrier) ξ - (γ : K.carrier))
      = K.val w (ξ - (contactRoot Q γ : K.carrier)) := by
  have hγ' : (1 : K.carrier) - (γ : K.carrier) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast Ne.symm hγ)
  have hnum :
      ((1 : K.carrier) - (γ : K.carrier)) *
        (ξ - (contactRoot Q γ : K.carrier)) ≠ 0 :=
    mul_ne_zero hγ' hroot
  rw [sourceCoordinate_sub_contact Q γ ξ hξ hγ]
  rw [val_div_of_ne_zero hK w hnum hξ,
      val_mul_of_ne_zero hK w hγ' hroot,
      hγu, hξu]
  omega

/-- At a place where distinct root differences are units, a positive
contact contributes exactly its own order to the product polynomial. -/
theorem val_pullbackPoly_at_root {K : TotallyRealField} (hK : GenuineTotallyReal K)
    (w : K.Place) (Q : ℚ) (C : Finset ℚ) {ξ : K.carrier} {θ : ℚ}
    (hθ : θ ∈ pullbackRoots Q C)
    (hsep : ∀ a ∈ pullbackRoots Q C, a ≠ θ → K.val w ((a : K.carrier) - (θ : K.carrier)) = 0)
    (hpos : 0 < K.val w (ξ - (θ : K.carrier))) :
    K.val w (Polynomial.aeval ξ (pullbackPoly Q C)) = K.val w (ξ - (θ : K.carrier)) := by
  classical
  have hξ : ξ - (θ : K.carrier) ≠ 0 := by
    intro he
    rw [he, hK.val_zero] at hpos
    omega
  have hne (a : ℚ) (ha : a ∈ pullbackRoots Q C) : ξ - (a : K.carrier) ≠ 0 := by
    by_cases h : a = θ
    · simpa [h] using hξ
    · intro he
      rw [sub_eq_zero.mp he, hsep a ha h] at hpos
      omega
  rw [eval_pullbackPoly, val_prod hK w _ _ hne]
  apply Finset.sum_eq_single_of_mem θ hθ
  intro a ha h
  have hunit := hsep a ha h
  have hd : (a : K.carrier) - (θ : K.carrier) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hdiff := val_sub_of_gt hK w hξ hd (by omega)
  rwa [sub_sub_sub_cancel_right, hunit] at hdiff

/-- Both the finite and infinite source contacts give a positive odd
valuation of the single pullback polynomial at every good place. -/
theorem source_odd_implies_pullback_odd {K : TotallyRealField} (hK : GenuineTotallyReal K)
    (w : K.Place) (Q : ℚ) (C : Finset ℚ) {ξ : K.carrier} (hξ : ξ ≠ 0) (hq : Q ≠ 0)
    (hqv : K.val w (Q : K.carrier) = 0)
    (hgood : ∀ γ ∈ C, γ ≠ 1 ∧ K.val w ((1 : K.carrier) - (γ : K.carrier)) = 0)
    (hsep : ∀ θ ∈ pullbackRoots Q C, ∀ a ∈ pullbackRoots Q C, a ≠ θ →
      K.val w ((a : K.carrier) - (θ : K.carrier)) = 0)
    (hsrc : SourceOddContact C w (sourceCoordinate (Q : K.carrier) ξ)) :
    0 < K.val w (Polynomial.aeval ξ (pullbackPoly Q C)) ∧
      Odd (K.val w (Polynomial.aeval ξ (pullbackPoly Q C))) := by
  let z := sourceCoordinate (Q : K.carrier) ξ
  have hQ : (Q : K.carrier) ≠ 0 := by exact_mod_cast hq
  have hv : K.val w (z - 1) = -K.val w ξ := by
    simp [z, sourceCoordinate, val_div_of_ne_zero hK w hQ hξ, hqv]
  rcases hsrc with ⟨hp, ho⟩ | ⟨γ, hγ, hp, ho⟩
  · change 0 < K.val w z⁻¹ at hp
    change Odd (K.val w z⁻¹) at ho
    have hz : z ≠ 0 := by intro he; simp [he, hK.val_zero] at hp
    have hi := val_div_of_ne_zero hK w (one_ne_zero : (1 : K.carrier) ≠ 0) hz
    rw [one_div, val_one hK, zero_sub] at hi
    have hw := val_sub_of_lt hK w hz one_ne_zero (by rw [val_one hK]; omega)
    have heq : K.val w ξ = K.val w z⁻¹ := by omega
    have ht : 0 ∈ pullbackRoots Q C := by simp [pullbackRoots]
    have hr := val_pullbackPoly_at_root hK w Q C (ξ := ξ) ht (hsep 0 ht) (by simpa [heq] using hp)
    simp only [Rat.cast_zero, sub_zero, heq] at hr
    rw [hr]
    exact ⟨hp, ho⟩
  · change 0 < K.val w (z - (γ : K.carrier)) at hp
    change Odd (K.val w (z - (γ : K.carrier))) at ho
    obtain ⟨hγ1, hγu⟩ := hgood γ hγ
    have hsub : z - (γ : K.carrier) ≠ 0 := by intro he; rw [he, hK.val_zero] at hp; omega
    have hunit : (1 : K.carrier) - (γ : K.carrier) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hγ1)
    have hz1 := val_sub_of_gt hK w hsub hunit (by omega)
    rw [sub_sub_sub_cancel_right, hγu] at hz1
    have hroot : ξ - (contactRoot Q γ : K.carrier) ≠ 0 := by
      intro he
      apply hsub
      simp [z, sourceCoordinate_sub_contact Q γ ξ hξ hγ1, he]
    have heq := val_sourceCoordinate_sub_contact_of_unit hK w Q γ hξ (by omega) hγ1 hγu hroot
    change K.val w (z - (γ : K.carrier)) = _ at heq
    have ht : contactRoot Q γ ∈ pullbackRoots Q C := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image_of_mem _ hγ
    rw [val_pullbackPoly_at_root hK w Q C ht (hsep _ ht) (by omega), ← heq]
    exact ⟨hp, ho⟩

end TotallyRealH10.Sec4_NumberFieldPullback
