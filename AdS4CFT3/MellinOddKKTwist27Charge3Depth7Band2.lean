import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-!
# Actual τ=27 p=3 q=7, normalized radial shell strip 2 through 3

Evaluate the unchanged original physical ancestors in dimensionless
coordinates, using certified relative spin shifts and the exact
original relative descendant. The literal expected trace is
the former absolute rational divided by the leading weight;
no original physical term is discarded.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth7Band2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band grid 3 7 5 2 2=101861553379457492014233872023/202871961191745328745539436544000:=by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth7Band2
