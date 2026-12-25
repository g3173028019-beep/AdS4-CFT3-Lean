import AdS4CFT3.MellinOddKKDepthNormalizedBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Bounded actual τ27 p=7 radial shell strip at q=6

This large-spin original trace is split before testing, keeping
the proved normalized physical transfer and exact rational sum.
Only the specified new ancestor shell interval enters this proof.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge7Depth6Band1
open MellinOddKKTwist27SourceGrid (next7)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000

theorem measured:band next7 7 6 4 1 1=154418875357177923488103427/2615619293154215554825681360650240:=by
  rw [←MellinOddKKDepthNormalizedBands.band_same next7 7 6 4 1 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge7Depth6Band1
