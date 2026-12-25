import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-! Disjoint original absolute τ29 actual charge 9, q=10,l=0,
radial shell 0, spin offsets 0 through 1. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth10Band0Shell0Spin0
open MellinOddKKTwist29SourceGrid (next9)
open MellinOddKKClosedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip next9 9 10 0 0 0 2=72886809995609454275175/5382622165611851469348143104 := by
  rw [←MellinOddKKPrunedShellPhysicalTrial.strip_same next9 9 10 0 0 0 2 (by norm_num)]
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge9Depth10Band0Shell0Spin0
