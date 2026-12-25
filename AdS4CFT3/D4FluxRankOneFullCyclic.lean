import AdS4CFT3.D4FluxRankOneReduction

/-! # Unrestricted N=1 nonabelian specialization equals the cyclic index

At arbitrary positive level, insert the surviving CS Fourier factor
exp(i kQ α) in the topological-charge sector Q and sum the finite
Laurent polynomial. This is precisely the ℤₖ-average of the free
matter superdeterminant. At zero angle it also agrees with the
unrestricted two-cocharacter ordinary index, including every Pauli
numerator and angular derivative coefficient, not just the chiral
ground ring. -/
noncomputable section
namespace AdS4CFT3.D4FluxRankOneFullCyclic
open RankOneBF (T ch)
open D4FluxAbelianAllOrderFock (electric)
open D4FluxAbelianIndexGauss (weight index fluxes cyclic weighted_sectors)
open D4FluxTopologicalIndexCoefficient (refined band physical_support forget)
open D4FluxRankOneReduction (coefficient_one)
theorem occupied (D k:ℕ) [NeZero k] (Q:ℤ) (r s:ℂ) (H:index D k Q r s≠0):Q∈fluxes D k := by
  classical
  unfold index at H
  obtain ⟨v,hv,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero H
  split at ne
  · rename_i eq;unfold fluxes;apply Finset.mem_image.mpr
    refine ⟨v,hv,?_⟩;rw [eq,Int.mul_comm,Int.mul_ediv_cancel _ (by exact_mod_cast NeZero.ne k)]
  · contradiction
theorem allowed (D k:ℕ) [NeZero k] (Q:ℤ) (r s:ℂ) (H:index D k Q r s≠0):Q∈band k D := by
  exact (physical_support 1 k D r s Q (by rwa [coefficient_one])).1
theorem chemical (D k:ℕ) [NeZero k] (r s:ℂ) (α:T):
    (∑Q∈band k D,refined 1 k D r s Q*ch ((k:ℤ)*Q) α)=cyclic D k r s α := by
  classical
  simp only [coefficient_one];rw [←weighted_sectors]
  let f:=fun Q:ℤ=>index D k Q r s*ch ((k:ℤ)*Q) α
  have E (Q:ℤ) (h:f Q≠0):index D k Q r s≠0:=by intro z;exact h (by simp [f,z])
  have B:∑'Q:ℤ,f Q=∑Q∈band k D,f Q:=tsum_eq_sum (fun Q N=>by by_contra h;exact N (allowed D k Q r s (E Q h)))
  have F:∑'Q:ℤ,f Q=∑Q∈fluxes D k,f Q:=tsum_eq_sum (fun Q N=>by by_contra h;exact N (occupied D k Q r s (E Q h)))
  exact B.symm.trans F
theorem full_at_zero (D k:ℕ) [NeZero k] (r s:ℂ):
    D4FluxCompleteIndexFiniteSum.full 1 k D r s=cyclic D k r s 0 := by
  rw [←forget]
  simpa only [AddCircle.fourier_eval_zero,mul_one] using chemical D k r s 0
end AdS4CFT3.D4FluxRankOneFullCyclic
#print axioms AdS4CFT3.D4FluxRankOneFullCyclic.chemical
#print axioms AdS4CFT3.D4FluxRankOneFullCyclic.full_at_zero
