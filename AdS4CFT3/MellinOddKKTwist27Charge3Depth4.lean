import AdS4CFT3.MellinOddKKTwist27NormalizedP3GridBridge
/-!
# τ=27, p=3, radial 4, spin 16

Evaluate this previously unverified original physical Ward
equation in the certified normalized candidate coordinates.
The exact normalization bridge gives the unchanged absolute
trial equality required by the existing triangle proof.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth4
open MellinOddKKTwist27SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKTwist27NormalizedP3Grid (grid)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000

theorem original:trial next3 3 4 8=row3 4:=by
  change trial next3 3 4 8=next3 4 8
  apply MellinOddKKTwist27NormalizedP3GridBridge.absolute 4 8 (by decide)
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge3Depth4
