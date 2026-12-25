import AdS4CFT3.MellinOddKKSingleSumPhysicalTrial
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Bounded actual τ27 p=5 radial shell strip at q=6

This large-spin original trace is split before testing, keeping
the proved normalized physical transfer and exact rational sum.
Only the specified new ancestor shell interval enters this proof.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band4
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000

theorem measured:band next5 5 6 5 4 2=20206779537173975246504393/28061109794805600861175840505856000:=by
  rw [←MellinOddKKSingleSumPhysicalTrial.band_same next5 5 6 5 4 2 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band4
