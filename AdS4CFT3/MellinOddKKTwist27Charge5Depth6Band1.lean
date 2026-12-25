import AdS4CFT3.MellinOddKKDirectNormalizedBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Bounded actual τ27 p=5 radial shell strip at q=6

This large-spin original trace is split before testing, keeping
the proved normalized physical transfer and exact rational sum.
Only the specified new ancestor shell interval enters this proof.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band1
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000

theorem measured:band next5 5 6 5 1 1=119096409737616327421779907/88781592007634516546654555898642432:=by
  rw [←MellinOddKKDirectNormalizedBands.band_same next5 5 6 5 1 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band1
