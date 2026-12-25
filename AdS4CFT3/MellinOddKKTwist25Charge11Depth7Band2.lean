import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=11, (q,l)=(7,0) radial shells 2 through 3

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge11Depth7Band2
open MellinOddKKTwist25SourceGrid (next11)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next11 11 7 0 2 2=12406560848402899107877393971337/424949315246602673481036878315520:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge11Depth7Band2
