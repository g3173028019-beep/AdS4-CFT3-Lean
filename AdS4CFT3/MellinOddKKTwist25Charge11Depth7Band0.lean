import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=11, (q,l)=(7,0) radial shells 0 through 0

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge11Depth7Band0
open MellinOddKKTwist25SourceGrid (next11)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next11 11 7 0 0 1=12839691638078220812515390981853/6898302586860302291377298362859520:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge11Depth7Band0
