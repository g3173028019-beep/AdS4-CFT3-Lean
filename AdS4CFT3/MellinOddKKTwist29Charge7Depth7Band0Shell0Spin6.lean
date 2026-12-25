import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-! Disjoint original absolute τ29 actual charge 7, q=7,l=4,
radial shell 0, spin offsets 6 through 6. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0Shell0Spin6
open MellinOddKKTwist29SourceGrid (next7)
open MellinOddKKClosedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip next7 7 7 4 0 6 1=4489536745447425/1584353955002765969195008 := by
  rw [←MellinOddKKPrunedShellPhysicalTrial.strip_same next7 7 7 4 0 6 1 (by norm_num)]
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0Shell0Spin6
