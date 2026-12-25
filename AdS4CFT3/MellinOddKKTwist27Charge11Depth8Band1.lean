import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=11, (q,l)=(8,0) radial shells 1 through 1

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge11Depth8Band1
open MellinOddKKTwist27SourceGrid (next11)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next11 11 8 0 1 1=391791549666013783277840579530439/162918533565044040002678765597491200:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge11Depth8Band1
