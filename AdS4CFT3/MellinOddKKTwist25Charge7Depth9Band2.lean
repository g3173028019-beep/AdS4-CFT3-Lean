import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=7, (q,l)=(9,0) radial shells 2 through 3

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge7Depth9Band2
open MellinOddKKTwist25SourceGrid (next7)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next7 7 9 0 2 2=86222032986349716313917380204435859/177290023304262120767502652766261608448:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge7Depth9Band2
