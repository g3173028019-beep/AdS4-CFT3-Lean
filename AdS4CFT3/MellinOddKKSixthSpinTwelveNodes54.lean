import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # Leading-twist spin twelve: physical charge equations 56–61

The angular inversion retains all lower spin ancestors in the four-leg
Mack wave. This is one disjoint piece of the degree-65 residual
certificate, not a standalone all-charge match. -/
namespace AdS4CFT3.MellinOddKKSixthSpinTwelveNodes54
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 90000000
set_option maxRecDepth 200000
private theorem q54:meshPoint table 0 6 54:=by decide +kernel
private theorem q55:meshPoint table 0 6 55:=by decide +kernel
private theorem q56:meshPoint table 0 6 56:=by decide +kernel
private theorem q57:meshPoint table 0 6 57:=by decide +kernel
private theorem q58:meshPoint table 0 6 58:=by decide +kernel
private theorem q59:meshPoint table 0 6 59:=by decide +kernel
theorem verified:interval table 0 6 54 6:=(concatenate (single q54) (concatenate (single q55) (concatenate (single q56) (concatenate (single q57) (concatenate (single q58) (single q59))))))
end AdS4CFT3.MellinOddKKSixthSpinTwelveNodes54
