import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=5, (q,l)=(10,1) radial shells 2 through 3

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band2
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next5 5 10 1 2 2=153885136814311193016883132942541864099/70392756495478048057592501319510969758515200:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next5 5 10 1 2 2 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band2
