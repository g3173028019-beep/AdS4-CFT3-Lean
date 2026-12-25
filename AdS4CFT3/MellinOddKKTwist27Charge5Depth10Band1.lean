import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=5, (q,l)=(10,1) radial shells 1 through 1

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band1
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next5 5 10 1 1 1=256328108725322505983982519241279619/458432358888679472996017087274858787635200:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next5 5 10 1 1 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band1
