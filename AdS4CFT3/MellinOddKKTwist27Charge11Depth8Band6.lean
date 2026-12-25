import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=11, (q,l)=(8,0) radial shells 6 through 7

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge11Depth8Band6
open MellinOddKKTwist27SourceGrid (next11)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next11 11 8 0 6 2=51820552146449851840406906753/55900045828377653083689399091200:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge11Depth8Band6
