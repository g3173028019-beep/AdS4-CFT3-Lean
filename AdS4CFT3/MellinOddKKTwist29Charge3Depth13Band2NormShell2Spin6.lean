import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p3,q=13,l=0,
radial shell 2, spin offsets 6 through 6. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin6
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 13 0 2 6 1=1007741173166230772693699875/4228475446690807719152925880526831616 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin6
