import AdS4CFT3.MellinOddKKDepthNormalizedTrial
import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=9, (q,l)=(9,0) radial shells 2 through 3

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge9Depth9Band2
open MellinOddKKTwist27SourceGrid (next9)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next9 9 9 0 2 2=2883222470397783534871111537355220064717/1979314642258633646690144608978917654528000:=by
  rw [←MellinOddKKDepthNormalizedBands.band_same next9 9 9 0 2 2 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge9Depth9Band2
