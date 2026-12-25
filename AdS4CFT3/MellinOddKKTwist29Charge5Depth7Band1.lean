import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=5, (q,l)=(7,5) radial shells 1 through 1

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band1
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next5 5 7 5 1 1=607991821470247868103786161699/1662568843631748292950424698168268554240:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next5 5 7 5 1 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band1
