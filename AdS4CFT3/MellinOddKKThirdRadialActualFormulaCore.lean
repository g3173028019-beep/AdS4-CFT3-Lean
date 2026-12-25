import AdS4CFT3.MellinOddKKThirdRadialClosedSource
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactor
import AdS4CFT3.MellinOddKKRelativePhysicalTransfer
import AdS4CFT3.MellinOddKKRelativeSpinSource
/-!
# Unique unchanged original third-inward primary residue expression

For dependency-minimal attachment after a cloud cache reset,
the exact original expression is defined here once. Its old
physical normalized_actual and absolute theorems remain in
the original module, which re-exports this definition.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialActualFormula
open MellinOddKKChargeReadout (a₀)
open MellinOddKKThirdRadialClosedSource (reducedThree)
open MellinOddKKRelativeSpinSource (radial spin)
open MellinOddKKRelativePhysicalTransfer (relative)
open MellinOddKKFirstRadialPublishedFactor (angularDifference)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
noncomputable section

def third (p l:ℕ):ℚ:=
  let A:=a₀ (p:ℚ);let J:=2*l
  radial A J 3*reducedThree A J-
    (relative p 0 l 3 l+
      spin A J 1*relative p 0 (l+1) 3 l+
      spin A J 2*relative p 0 (l+2) 3 l+
      spin A J 3*relative p 0 (l+3) 3 l)-
    (angularDifference A J*relative p 1 l 2 l+
      spin A J 1*angularDifference A (J+2:ℕ)*relative p 1 (l+1) 2 l+
      spin A J 2*angularDifference A (J+4:ℕ)*relative p 1 (l+2) 2 l)-
    (simplified A J*relative p 2 l 1 l+
      spin A J 1*simplified A (J+2:ℕ)*relative p 2 (l+1) 1 l)

end
end AdS4CFT3.MellinOddKKThirdRadialActualFormula
