import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-! Disjoint original absolute τ29 actual charge 9, q=10,l=0,
radial shell 0, spin offsets 2 through 3. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth10Band0Shell0Spin2
open MellinOddKKTwist29SourceGrid (next9)
open MellinOddKKClosedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip next9 9 10 0 0 2 2=10032264586233295178593617/2315769674789775789851089567744 := by
  rw [←MellinOddKKPrunedShellPhysicalTrial.strip_same next9 9 10 0 0 2 2 (by norm_num)]
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge9Depth10Band0Shell0Spin2
