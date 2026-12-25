import AdS4CFT3.MellinOddKKTwist27Charge7Depth6Band0
import AdS4CFT3.MellinOddKKTwist27Charge7Depth6Band1
import AdS4CFT3.MellinOddKKTwist27Charge7Depth6Band2
import AdS4CFT3.MellinOddKKTwist27Charge7Depth6Band4
/-!
# Assemble the complete original τ27 p=7 q=6 equation

The large-spin radial ancestry has four bounded verified trace
strips. Join the exact contributions and evaluate only the new
closed source and physical primary head.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge7Depth6
open MellinOddKKTwist27SourceGrid (next7 row7)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000

theorem original:trial next7 7 6 4=row7 6:=by
  rw [trial_band]
  have H:band next7 7 6 4 0 1 + band next7 7 6 4 1 1 + band next7 7 6 4 2 2 + band next7 7 6 4 4 2=band next7 7 6 4 0 6:=by
    rw [←MellinOddKKClosedRadialBands.append next7 7 6 4 0 1 1,
      ←MellinOddKKClosedRadialBands.append next7 7 6 4 0 2 2,
      ←MellinOddKKClosedRadialBands.append next7 7 6 4 0 4 2]
  rw [←H,MellinOddKKTwist27Charge7Depth6Band0.measured,
    MellinOddKKTwist27Charge7Depth6Band1.measured,
    MellinOddKKTwist27Charge7Depth6Band2.measured,
    MellinOddKKTwist27Charge7Depth6Band4.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge7Depth6
