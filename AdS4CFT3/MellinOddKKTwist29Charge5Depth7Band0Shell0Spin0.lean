import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-! Disjoint original absolute τ29 actual charge 5, q=7,l=5,
radial shell 0, spin offsets 0 through 1. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0Shell0Spin0
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip next5 5 7 5 0 0 2=-12072876681544509818561145/1314750928026957129936001331888128 := by
  rw [←MellinOddKKPrunedShellPhysicalTrial.strip_same next5 5 7 5 0 0 2 (by norm_num)]
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0Shell0Spin0
