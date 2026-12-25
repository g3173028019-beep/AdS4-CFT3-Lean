import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=11, (q,l)=(7,0) radial shells 1 through 1

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge11Depth7Band1
open MellinOddKKTwist25SourceGrid (next11)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next11 11 7 0 1 1=532934653144018660160040042175/69073647271729198246749769039872:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge11Depth7Band1
