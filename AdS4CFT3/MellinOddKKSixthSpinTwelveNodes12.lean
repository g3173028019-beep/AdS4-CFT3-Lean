import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # Leading-twist spin twelve: physical charge equations 14–19

The angular inversion retains all lower spin ancestors in the four-leg
Mack wave. This is one disjoint piece of the degree-65 residual
certificate, not a standalone all-charge match. -/
namespace AdS4CFT3.MellinOddKKSixthSpinTwelveNodes12
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 90000000
set_option maxRecDepth 200000
private theorem q12:meshPoint table 0 6 12:=by decide +kernel
private theorem q13:meshPoint table 0 6 13:=by decide +kernel
private theorem q14:meshPoint table 0 6 14:=by decide +kernel
private theorem q15:meshPoint table 0 6 15:=by decide +kernel
private theorem q16:meshPoint table 0 6 16:=by decide +kernel
private theorem q17:meshPoint table 0 6 17:=by decide +kernel
theorem verified:interval table 0 6 12 6:=(concatenate (single q12) (concatenate (single q13) (concatenate (single q14) (concatenate (single q15) (concatenate (single q16) (single q17))))))
end AdS4CFT3.MellinOddKKSixthSpinTwelveNodes12
