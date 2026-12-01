import Mathlib

set_option autoImplicit false

/-!
# The Mordell–Weil rank from an isogeny index

The argument works on the torsion-free quotient of the actual point group.
On that quotient the isogeny is injective, and the index of its square
is the index of multiplication by three.
-/

namespace TotallyRealH10.Sec2_MordellWeilDescent

open Function Module

variable {G : Type*} [AddCommGroup G]

/-- An isogeny of index nine, with kernel of order three and square equal to
multiplication by three up to a group automorphism, forces additive rank two. -/
theorem rank_of_index_nine [Module.Finite ℤ G] (φ : G →+ G) (u : G ≃+ G)
    (hSquare : ∀ x, φ (φ x) = u (3 • x))
    (hKer : Nat.card φ.ker = 3) (hIndex : φ.range.index = 9) :
    Module.finrank ℤ G = 2 := by
  let T := AddCommGroup.torsion G
  let Q := G ⧸ T
  let q : G →+ Q := QuotientAddGroup.mk' T
  have hT (x : G) : x ∈ T ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0 :=
    isOfFinAddOrder_iff_nsmul_eq_zero
  have hφT (x : G) : φ x ∈ T ↔ x ∈ T := by
    constructor
    · intro hx
      obtain ⟨n, hn, hz⟩ := (hT _).mp hx
      have hm : n • (3 • x) = 0 := u.injective (by
        rw [map_nsmul, ← hSquare, ← map_nsmul, hz, map_zero, map_zero])
      exact (hT _).mpr ⟨3 * n, by omega, by rw [mul_nsmul]; exact hm⟩
    · intro hx
      obtain ⟨n, hn, hz⟩ := (hT _).mp hx
      exact (hT _).mpr ⟨n, hn, by rw [← map_nsmul, hz, map_zero]⟩
  let f : Q →+ Q := QuotientAddGroup.map T T φ (fun x hx => (hφT x).mpr hx)
  have hf (x : G) : f (q x) = q (φ x) := rfl
  have hq : Surjective q := QuotientAddGroup.mk'_surjective T
  have hqker : q.ker = T := QuotientAddGroup.ker_mk' T
  have hq0 (x : G) : q x = 0 ↔ x ∈ T := by
    rw [← AddMonoidHom.mem_ker, hqker]
  let _ : Module.Finite ℤ Q := Module.Finite.of_surjective q.toIntLinearMap hq
  let _ : Module.IsTorsionFree ℤ Q := by
    change Module.IsTorsionFree ℤ (G ⧸ T.toIntSubmodule)
    rw [show T.toIntSubmodule = Submodule.torsion ℤ G by
      change (AddCommGroup.torsion G).toIntSubmodule = _
      rw [← Submodule.torsion_int, Submodule.toAddSubgroup_toIntSubmodule]]
    infer_instance
  have hfSq : (f.comp f).range = (nsmulAddMonoidHom (α := Q) 3).range := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := hq z
      exact ⟨q (u x), by simp [hf, hSquare]⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := hq z
      exact ⟨q (u.symm x), by simp [hf, hSquare]⟩
  have hfInj : Injective f := by
    rw [← AddMonoidHom.ker_eq_bot_iff]
    apply (AddSubgroup.eq_bot_iff_forall _).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := hq y
    change f (q x) = 0 at hy
    exact (hq0 x).mpr ((hφT x).mp ((hq0 _).mp (by simpa only [← hf] using hy)))
  have hTfinite : Finite T := by
    change Finite T.toIntSubmodule
    rw [show T.toIntSubmodule = Submodule.torsion ℤ G by
      change (AddCommGroup.torsion G).toIntSubmodule = _
      rw [← Submodule.torsion_int, Submodule.toAddSubgroup_toIntSubmodule]]
    exact Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  let _ : Finite T := hTfinite
  let fT : T →+ T := (φ.comp T.subtype).codRestrict T (fun x => (hφT x).mpr x.prop)
  have hrT : fT.range = (φ.range ⊓ T).addSubgroupOf T := by
    ext t
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x, rfl⟩, (fT x).prop⟩
    · rintro ⟨⟨x, hxt⟩, _⟩
      exact ⟨⟨x, (hφT x).mp (hxt.symm ▸ t.prop)⟩, Subtype.ext hxt⟩
  have hKerT : Nat.card fT.ker = 3 := by
    rw [← hKer]
    refine Nat.card_congr {
      toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.prop⟩
      invFun := fun x => ⟨⟨x.val, (hφT x).mp (by
        simp [show φ x = 0 from x.prop])⟩, Subtype.ext x.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrel : φ.range.relIndex (φ.range ⊔ T) = 3 := by
    rw [AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right,
      AddSubgroup.relIndex, ← hrT, AddSubgroup.index_range, hKerT]
  have hqrange : f.range = φ.range.map q := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := hq z
      exact ⟨φ x, ⟨x, rfl⟩, (hf x).symm⟩
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨q x, hf x⟩
  have hfIndex : f.range.index = 3 := by
    rw [hqrange, AddSubgroup.index_map, hqker,
      AddMonoidHom.range_eq_top_of_surjective _ hq, AddSubgroup.index_top, mul_one]
    have hm := AddSubgroup.relIndex_mul_index
      (H := φ.range) (K := φ.range ⊔ T) le_sup_left
    rw [hrel, hIndex] at hm
    omega
  have hindexSq : (f.comp f).range.index = 9 := by
    rw [AddMonoidHom.range_comp, AddSubgroup.index_map, f.ker_eq_bot_iff.mpr hfInj,
      sup_bot_eq, hfIndex]
  rw [hfSq, AddSubgroup.index_range_nsmul] at hindexSq
  rw [← finrank_quotient_torsion_eq]
  change Module.finrank ℤ Q = 2
  exact Nat.pow_right_injective (by decide : 1 < 3) (hindexSq.trans (by decide : 9 = 3 ^ 2))

end TotallyRealH10.Sec2_MordellWeilDescent
