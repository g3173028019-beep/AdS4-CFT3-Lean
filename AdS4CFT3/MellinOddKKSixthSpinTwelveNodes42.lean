import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # Leading-twist spin twelve: physical charge equations 44–49

The angular inversion retains all lower spin ancestors in the four-leg
Mack wave. This is one disjoint piece of the degree-65 residual
certificate, not a standalone all-charge match. -/
namespace AdS4CFT3.MellinOddKKSixthSpinTwelveNodes42
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 90000000
set_option maxRecDepth 200000
private theorem q42:meshPoint table 0 6 42:=by decide +kernel
private theorem q43:meshPoint table 0 6 43:=by decide +kernel
private theorem q44:meshPoint table 0 6 44:=by decide +kernel
private theorem q45:meshPoint table 0 6 45:=by
  simp only [meshPoint,Nat.cast_one,Nat.cast_ofNat,show (45:ℚ)+2=47 by norm_num,show (45:ℕ)+2=47 by decide]
  exact MellinOddKKSixthHeldOutCharge.spin12
private theorem q46:meshPoint table 0 6 46:=by decide +kernel
private theorem q47:meshPoint table 0 6 47:=by decide +kernel
theorem verified:interval table 0 6 42 6:=(concatenate (single q42) (concatenate (single q43) (concatenate (single q44) (concatenate (single q45) (concatenate (single q46) (single q47))))))
end AdS4CFT3.MellinOddKKSixthSpinTwelveNodes42
