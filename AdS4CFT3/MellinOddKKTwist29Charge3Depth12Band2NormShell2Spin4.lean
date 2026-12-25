import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p3,q=12,l=1,
radial shell 2, spin offsets 4 through 4. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band2NormShell2Spin4
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 12 1 2 4 1=103988783553787346056673652525/349739555322750022256005980274819072 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band2NormShell2Spin4
