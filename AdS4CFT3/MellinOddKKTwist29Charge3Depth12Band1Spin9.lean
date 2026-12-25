import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=12,l=1
radial shell 1, spin offsets 9 through 9. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin9
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 12 1 1 9 1=-1540770535807119095/6538018406428504253223927808 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin9
