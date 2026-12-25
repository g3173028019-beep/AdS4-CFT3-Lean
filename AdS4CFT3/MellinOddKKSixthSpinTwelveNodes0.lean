import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # Leading-twist spin twelve: physical charge equations 2–7

The angular inversion retains all lower spin ancestors in the four-leg
Mack wave. This is one disjoint piece of the degree-65 residual
certificate, not a standalone all-charge match. -/
namespace AdS4CFT3.MellinOddKKSixthSpinTwelveNodes0
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 90000000
set_option maxRecDepth 200000
private theorem q0:meshPoint table 0 6 0:=by decide +kernel
private theorem q1:meshPoint table 0 6 1:=by
  simp only [meshPoint,Nat.cast_one,Nat.cast_ofNat,show (1:ℚ)+2=3 by norm_num,show (1:ℕ)+2=3 by decide]
  exact MellinOddKKSixthPhysicalSlice.spin12
private theorem q2:meshPoint table 0 6 2:=by decide +kernel
private theorem q3:meshPoint table 0 6 3:=by decide +kernel
private theorem q4:meshPoint table 0 6 4:=by decide +kernel
private theorem q5:meshPoint table 0 6 5:=by decide +kernel
theorem verified:interval table 0 6 0 6:=(concatenate (single q0) (concatenate (single q1) (concatenate (single q2) (concatenate (single q3) (concatenate (single q4) (single q5))))))
end AdS4CFT3.MellinOddKKSixthSpinTwelveNodes0
