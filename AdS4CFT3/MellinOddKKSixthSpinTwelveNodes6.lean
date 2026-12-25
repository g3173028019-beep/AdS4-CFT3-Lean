import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # Leading-twist spin twelve: physical charge equations 8–13

The angular inversion retains all lower spin ancestors in the four-leg
Mack wave. This is one disjoint piece of the degree-65 residual
certificate, not a standalone all-charge match. -/
namespace AdS4CFT3.MellinOddKKSixthSpinTwelveNodes6
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 90000000
set_option maxRecDepth 200000
private theorem q6:meshPoint table 0 6 6:=by decide +kernel
private theorem q7:meshPoint table 0 6 7:=by decide +kernel
private theorem q8:meshPoint table 0 6 8:=by decide +kernel
private theorem q9:meshPoint table 0 6 9:=by decide +kernel
private theorem q10:meshPoint table 0 6 10:=by decide +kernel
private theorem q11:meshPoint table 0 6 11:=by decide +kernel
theorem verified:interval table 0 6 6 6:=(concatenate (single q6) (concatenate (single q7) (concatenate (single q8) (concatenate (single q9) (concatenate (single q10) (single q11))))))
end AdS4CFT3.MellinOddKKSixthSpinTwelveNodes6
