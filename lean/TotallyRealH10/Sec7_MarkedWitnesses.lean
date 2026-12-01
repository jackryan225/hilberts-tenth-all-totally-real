import TotallyRealH10.ExternalInputs
import Mathlib.GroupTheory.IndexNSmul

/-!
# Simultaneous finite-index conditions on the marked curve

Local reduction and depth subgroups in §7 are pulled back to subgroups of
the global point group. A product of their indices gives one multiple of
the first CM basis point meeting all the conditions at once.
-/

namespace TotallyRealH10.Sec7_MarkedWitnesses

open scoped BigOperators

theorem simultaneous_witness {K : TotallyRealField} {E : MarkedCarrier K}
    (hCM : ConcreteCMRankOne E) {ι : Type*} [Fintype ι]
    (U : ι → AddSubgroup E.points) (hU : ∀ i, (U i).index ≠ 0) :
    ∃ S : E.points, S ≠ 0 ∧ (∃ T : E.points, (3 : ℕ) • T = S) ∧ ∀ i, S ∈ U i := by
  classical
  obtain ⟨P, Q, _, hInj, hImage, _⟩ := hCM
  let N : ℕ := ∏ i, (U i).index
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hU i)
  refine ⟨N • P, ?_, (hImage _).mpr ⟨((N : ℤ), 0), by simp⟩, ?_⟩
  · intro hz
    have he := @hInj ((N : ℤ), 0) (0, 0) (by simpa using hz)
    have he0 : (N : ℤ) = 0 := congrArg Prod.fst he
    exact hN (by exact_mod_cast he0)
  · intro i
    have hd : (U i).index ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨c, hc⟩ := hd
    rw [hc, mul_nsmul]
    exact (U i).nsmul_mem ((U i).nsmul_index_mem P) _

end TotallyRealH10.Sec7_MarkedWitnesses
