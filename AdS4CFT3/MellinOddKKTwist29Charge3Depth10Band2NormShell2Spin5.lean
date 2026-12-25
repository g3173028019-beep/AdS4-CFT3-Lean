import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p3,q=10,l=3,
radial shell 2, spin offsets 5 through 5. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin5
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 10 3 2 5 1=-3388059044579667306225/208702834476190846878220288 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin5
