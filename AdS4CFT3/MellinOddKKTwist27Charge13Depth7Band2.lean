import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=13, (q,l)=(7,0) radial shells 2 through 3

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge13Depth7Band2
open MellinOddKKTwist27SourceGrid (next13)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next13 13 7 0 2 2=209254307492846221429984824863637/3396100315079585565738710283059200:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge13Depth7Band2
