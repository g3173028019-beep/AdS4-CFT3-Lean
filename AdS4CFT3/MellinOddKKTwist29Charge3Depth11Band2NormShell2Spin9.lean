import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p3,q=11,l=2,
radial shell 2, spin offsets 9 through 9. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin9
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 11 2 2 9 1=-451856679060625/1456426937773094835585024 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin9
