import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=9, (q,l)=(7,1) radial shells 4 through 5

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge9Depth7Band4
open MellinOddKKTwist25SourceGrid (next9)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next9 9 7 1 4 2=30125331870238924280030355165/94740321877781639316557835272192:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge9Depth7Band4
