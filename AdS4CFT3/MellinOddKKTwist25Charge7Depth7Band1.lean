import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=7, (q,l)=(7,2) radial shells 1 through 1

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge7Depth7Band1
open MellinOddKKTwist25SourceGrid (next7)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next7 7 7 2 1 1=265595831140845551925402111/53232455040281724757210549977088:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge7Depth7Band1
