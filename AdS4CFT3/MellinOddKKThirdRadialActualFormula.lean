import AdS4CFT3.MellinOddKKThirdRadialActualFormulaCore
import AdS4CFT3.MellinOddKKNormalizedTrialRows
import AdS4CFT3.MellinOddKKThirdRadialClosedSource
import AdS4CFT3.MellinOddKKNormalizedPhysicalRecurrence
/-!
# Explicit all-spin q=3 actual primary readout

The four original bare residues and the nine actual ancestor
contributions are kept separate. The first two inward primary
towers have already been solved, so this is a finite explicit
all-spin formula, with only the physical depth-three off-diagonal
descendant readouts remaining as finite sums. It is not a claim
that the final third-inward rational function has been reduced
to one closed spin polynomial.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialActualFormula
open Finset
open MellinOddKKChargeReadout (a₀ head₀ spectrum)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKSpinFactoredSource (reduced)
open MellinOddKKThirdRadialClosedSource (reducedThree)
open MellinOddKKRelativeSpinSource (radial spin weight_pos)
open MellinOddKKRelativePhysicalTransfer (relative)
open MellinOddKKNormalizedPhysicalRecurrence (normalized)
open MellinOddKKFirstRadialPublishedFactor (angularDifference)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
noncomputable section

theorem reduced_exact (p l:ℕ) (hp:1<(p:ℚ)):
    reduced p 3 l=reducedThree (a₀ p) (2*l:ℕ):=by
  have H:=MellinOddKKSpinFactoredSource.physical hp 3 l
  rw [MellinOddKKThirdRadialClosedSource.actual hp l] at H
  have W:weight (a₀ (p:ℚ)+3) (2*l)≠0:=(weight_pos (by unfold a₀;linarith) _).ne'
  exact ((mul_right_inj' W).mp H).symm


theorem spin_zero (A:ℚ) (J:ℕ):spin A J 0=1:=by
  simp [spin,MellinOddKKCompositionQuadrature.poch]

theorem normalized_actual (p l:ℕ) (hp:1<(p:ℚ)):
    normalized p 3 l=third p l:=by
  rw [MellinOddKKNormalizedPhysicalRecurrence.actual p 3 l hp,reduced_exact p l hp]
  norm_num only [show (3:ℕ)+1=4 by decide,show 3-0=3 by decide,show 3-1=2 by decide,
    show 3-2=1 by decide,show (2:ℕ)+1=3 by decide,show (1:ℕ)+1=2 by decide,
    sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  simp only [MellinOddKKNormalizedPhysicalRecurrence.zero p _ hp,
    MellinOddKKNormalizedPhysicalRecurrence.one p _ hp,MellinOddKKNormalizedPhysicalRecurrence.two p _ hp,
    spin_zero,mul_one,one_mul]
  unfold third
  dsimp only
  rw [show 2*(l+1)=2*l+2 by omega,show 2*(l+2)=2*l+4 by omega]
  ring

theorem absolute (p l:ℕ) (hp:1<(p:ℚ)):
    spectrum p 3 l=weight (a₀ p) (2*l)*third p l/head₀ p 3 (2*l):=by
  apply MellinOddKKNormalizedTrialRows.to_absolute p 3 l hp
  exact normalized_actual p l hp

#print axioms absolute
end
end AdS4CFT3.MellinOddKKThirdRadialActualFormula
