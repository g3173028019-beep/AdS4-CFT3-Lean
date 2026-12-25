import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=13, (q,l)=(7,0) radial shells 6 through 6

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge13Depth7Band6
open MellinOddKKTwist27SourceGrid (next13)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next13 13 7 0 6 1=105865983388981845907/49844314766786319876096:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge13Depth7Band6
