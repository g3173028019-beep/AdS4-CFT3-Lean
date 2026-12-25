import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# τ=29, p=13, radial 0, spin 16

The actual closed source is reduced with corrected lower-radial
even band projections only. This is a new original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge13Depth0
open MellinOddKKTwist29SourceGrid (next13 row13)
open MellinOddKKClosedTrialRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next13 13 0 8=row13 0:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.trial_same next13 13 0 8 (by norm_num)]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge13Depth0
