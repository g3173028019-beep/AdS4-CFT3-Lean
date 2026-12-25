import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-! Disjoint original absolute τ29 actual charge 7, q=7,l=4,
radial shell 0, spin offsets 7 through 7. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0Shell0Spin7
open MellinOddKKTwist29SourceGrid (next7)
open MellinOddKKClosedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip next7 7 7 4 0 7 1=-458147323095/2361183241434822606848 := by
  rw [←MellinOddKKPrunedShellPhysicalTrial.strip_same next7 7 7 4 0 7 1 (by norm_num)]
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0Shell0Spin7
