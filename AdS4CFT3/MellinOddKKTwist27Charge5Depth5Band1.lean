import AdS4CFT3.MellinOddKKDirectNormalizedBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Bounded actual τ27 p=5 radial shell strip at q=5

This large-spin original trace is split before testing, keeping
the proved normalized physical transfer and exact rational sum.
Only the specified new ancestor shell interval enters this proof.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth5Band1
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000

theorem measured:band next5 5 5 6 1 1=9332791302732856292172683/33236443973362893318656838850314240:=by
  rw [←MellinOddKKDirectNormalizedBands.band_same next5 5 5 6 1 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth5Band1
