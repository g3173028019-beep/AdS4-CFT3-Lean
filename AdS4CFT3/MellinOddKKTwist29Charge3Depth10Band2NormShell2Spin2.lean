import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p3,q=10,l=3,
radial shell 2, spin offsets 2 through 3. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin2
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 10 3 2 2 2=50574709715407904927437969265/1002498218708587975393388959629312 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin2
