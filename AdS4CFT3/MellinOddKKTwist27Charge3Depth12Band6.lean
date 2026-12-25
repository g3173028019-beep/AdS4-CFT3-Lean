import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-!
# Actual τ=27 p=3 q=12, normalized radial shell strip 6 through 8

Evaluate the unchanged original physical ancestors in dimensionless
coordinates, using certified relative spin shifts and the exact
original relative descendant. The literal expected trace is
the former absolute rational divided by the leading weight;
no original physical term is discarded.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band6
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band grid 3 12 0 6 3=404008801699703389810410481952828371619/4176820199868404492167305058763170432155648000:=by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band6
