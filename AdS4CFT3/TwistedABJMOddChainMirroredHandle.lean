import AdS4CFT3.TwistedABJMOddChainActualHandleLimit
import AdS4CFT3.TwistedABJMMirrorInverseStarBranch
import AdS4CFT3.TwistedABJMInverseMirrorHandle
/-! # Arbitrary rank opposite-node collision chain
The exact node-interchange symmetry gives the right-excess odd chain
from any complete left-excess branch, retaining the same actual
genus-three finite handle. This needs no second Jacobian computation
and makes no claim about whether the complete physical sum cancels. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Filter
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

theorem actual_mirrored_odd_chain_handle {s:ℂ}(ns:s≠0)(P:s^k=D.τ):
    ∃G:ℂ→Normals m,D.GenuineOddChainGerm G ∧
      (∀ᶠt:ℂ in 𝓝[≠](0:ℂ),
        solutions k D.τ⁻¹ (pairedMass D.a⁻¹ D.b⁻¹ (-t))
          (mirrorLow s (D.actualHigh (t,G t))) (mirrorHigh s (D.actualLow (t,G t)))∧
        configurationRegular (pairedMass D.a⁻¹ D.b⁻¹ (-t))
          (mirrorLow s (D.actualHigh (t,G t))) (mirrorHigh s (D.actualLow (t,G t)))∧
        Function.Injective (mirrorLow s (D.actualHigh (t,G t)))∧
        Function.Injective (mirrorHigh s (D.actualLow (t,G t))))∧
      D.extendedOddHandle (0,0)≠0∧
      Tendsto (fun t=>handleElement k D.τ⁻¹ (pairedMass D.a⁻¹ D.b⁻¹ (-t))
          (mirrorLow s (D.actualHigh (t,G t))) (mirrorHigh s (D.actualLow (t,G t))))
        (𝓝[≠](0:ℂ)) (𝓝 (D.extendedOddHandle (0,0))):=by
  obtain ⟨G,H,N,lim⟩:=D.every_admissible_odd_chain_has_surviving_orbital_weight
  refine ⟨G,H,?_,N,?_⟩
  · filter_upwards [H.2.2] with t R
    have rows:=mirror_original_rows (pairedMass D.a D.b t) (paired_mass_entries_nonzero D.na D.nb t)
      (paired_mass_product_one D.na D.nb t) D.nt ns k P _ _ R.1 R.2.1
    have reg:=mirror_original_regularity (pairedMass D.a D.b t)
      (paired_mass_entries_nonzero D.na D.nb t) ns _ _ R.2.1
    rw [inverse_paired_mass] at rows reg
    exact ⟨rows,reg,mirror_weyl_distinct ns _ _ R.2.2.1 R.2.2.2⟩
  · apply lim.congr'
    filter_upwards [H.2.2] with t R
    have E:=complete_original_handle_mirror (pairedMass D.a D.b t)
      (paired_mass_entries_nonzero D.na D.nb t) (paired_mass_product_one D.na D.nb t)
      D.nt ns k P _ _ R.1 R.2.1
    rw [inverse_paired_mass] at E
    exact E.symm

#print axioms actual_mirrored_odd_chain_handle
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

