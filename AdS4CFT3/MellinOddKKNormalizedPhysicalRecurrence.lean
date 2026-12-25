import AdS4CFT3.MellinOddKKNormalizedPhysicalRecurrenceCore
import AdS4CFT3.MellinOddKKSecondRadialActualAncestors
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorCombine
/-!
# Explicit low-depth specializations of the normalized physical recurrence

The original normalized definition and its all-depth equation are
re-exported by the dependency-minimal core. The q=0,1,2 specialization
proofs and public API remain the original ones, without duplicating
arithmetic definitions or altering any proof statement.
-/
namespace AdS4CFT3.MellinOddKKNormalizedPhysicalRecurrence
open Finset
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKSpinFactoredSource (reduced)
open MellinOddKKRelativeSpinSource (radial spin weight_radial weight_spin weight_pos)
open MellinOddKKRelativePhysicalTransfer (relative)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKClosedProjectedRecurrence (exactSource)
noncomputable section

theorem zero (p l:ℕ) (hp:1<(p:ℚ)):normalized p 0 l=1:=by
  unfold normalized
  rw [MellinOddKKSecondRadialActualAncestors.leadingHead p l hp]
  exact div_self (weight_pos (by unfold a₀;linarith) _).ne'

theorem one (p l:ℕ) (hp:1<(p:ℚ)):
    normalized p 1 l=MellinOddKKFirstRadialPublishedFactor.angularDifference (a₀ p) (2*l:ℕ):=by
  unfold normalized
  rw [MellinOddKKSecondRadialActualAncestors.firstHead p l hp]
  have W:weight (a₀ (p:ℚ)) (2*l)≠0:=(weight_pos (by unfold a₀;linarith) _).ne'
  field_simp [W]

theorem two (p l:ℕ) (hp:1<(p:ℚ)):
    normalized p 2 l=MellinOddKKSecondRadialPrimaryFactor.simplified (a₀ p) (2*l:ℕ):=by
  unfold normalized
  rw [MellinOddKKSecondRadialActualAncestors.actualResidual p l hp,
    MellinOddKKSecondRadialPrimaryFactorCombine.reduced (by unfold a₀;linarith) (by positivity)]
  have H:head₀ p 2 (2*l)≠0:=(MellinOddKKFiniteWardWindow.head_pos hp 2 (2*l)).ne'
  have W:weight (a₀ p) (2*l)≠0:=(weight_pos (by unfold a₀;linarith) _).ne'
  field_simp [H,W]

#print axioms two
end
end AdS4CFT3.MellinOddKKNormalizedPhysicalRecurrence
