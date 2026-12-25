import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=11, (q,l)=(7,1) radial shells 2 through 3

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge11Depth7Band2
open MellinOddKKTwist27SourceGrid (next11)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next11 11 7 1 2 2=96794258542772984018011915933743361/57007910203301660330937344728655462400:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge11Depth7Band2
