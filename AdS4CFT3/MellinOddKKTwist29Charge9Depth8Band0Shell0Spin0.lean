import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-! Disjoint original absolute τ29 actual charge 9, q=8,l=2,
radial shell 0, spin offsets 0 through 1. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0Shell0Spin0
open MellinOddKKTwist29SourceGrid (next9)
open MellinOddKKClosedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip next9 9 8 2 0 0 2=-3814203939584387945461875/1137379202730279490647052255232 := by
  rw [←MellinOddKKPrunedShellPhysicalTrial.strip_same next9 9 8 2 0 0 2 (by norm_num)]
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0Shell0Spin0
