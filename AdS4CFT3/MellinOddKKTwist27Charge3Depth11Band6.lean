import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-!
# Actual τ=27 p=3 q=11, normalized radial shell strip 6 through 8

Evaluate the unchanged original physical ancestors in dimensionless
coordinates, using certified relative spin shifts and the exact
original relative descendant. The literal expected trace is
the former absolute rational divided by the leading weight;
no original physical term is discarded.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band6
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band grid 3 11 1 6 3=13161637751506467535844943920321825/39298039514890902480068730391588969119744:=by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band6
