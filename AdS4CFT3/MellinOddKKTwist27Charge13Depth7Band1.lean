import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=13, (q,l)=(7,0) radial shells 1 through 1

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge13Depth7Band1
open MellinOddKKTwist27SourceGrid (next13)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next13 13 7 0 1 1=13844176824138130702964128081715/916947085071488102749451776425984:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge13Depth7Band1
