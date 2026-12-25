import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p5,q=9,l=3 disjoint original normalized
radial shell 1, spin offsets 2 through 3. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band1NormSpin2
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 9 3 1 2 2=6962194138165625522539877375/15005881950207330514029193986048 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band1NormSpin2
