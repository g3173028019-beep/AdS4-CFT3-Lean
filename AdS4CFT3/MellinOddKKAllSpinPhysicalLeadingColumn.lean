import AdS4CFT3.MellinOddKKPhysicalCollinearKernel
import AdS4CFT3.MellinOddKKBarnesNewtonCoordinates
/-!
# Unconditional all-spin primary collinear kernel from the actual Mack source

The two generic finite-difference identities are the archival theorems
for the original Newton coordinates. No finite-spin extrapolation or
scalar-block equality has been added as an assumption.
-/
namespace AdS4CFT3.MellinOddKKAllSpinPhysicalLeadingColumn
open MellinOddKKChargeReadout (head₀)
open MellinOddKKPhysicalCollinearKernel (kernel from_mack)
open MellinOddKKBarnesNewtonCoordinates (base_coordinate other_coordinate)
noncomputable section

theorem physical (p i J n:ℕ):
    let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2
    MellinOddKKIntegerReplay.block p i J 0 n=head₀ p i J*kernel A J n:=
  from_mack p i J n (fun j _ k _=>base_coordinate j k) (fun A=>other_coordinate A n J)

theorem diagonal (p i J:ℕ):MellinOddKKIntegerReplay.block p i J 0 J=head₀ p i J:=by
  rw [physical];simp [kernel,MellinOddKKCompositionQuadrature.poch]

theorem forbidden (p i J n:ℕ) (below:n<J):MellinOddKKIntegerReplay.block p i J 0 n=0:=by
  rw [physical];simp [kernel,show ¬J≤n by omega]

#print axioms physical
end
end AdS4CFT3.MellinOddKKAllSpinPhysicalLeadingColumn
