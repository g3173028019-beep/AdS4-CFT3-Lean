import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # Leading-twist spin twelve: physical charge equations 50–55

The angular inversion retains all lower spin ancestors in the four-leg
Mack wave. This is one disjoint piece of the degree-65 residual
certificate, not a standalone all-charge match. -/
namespace AdS4CFT3.MellinOddKKSixthSpinTwelveNodes48
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 90000000
set_option maxRecDepth 200000
private theorem q48:meshPoint table 0 6 48:=by decide +kernel
private theorem q49:meshPoint table 0 6 49:=by decide +kernel
private theorem q50:meshPoint table 0 6 50:=by decide +kernel
private theorem q51:meshPoint table 0 6 51:=by decide +kernel
private theorem q52:meshPoint table 0 6 52:=by decide +kernel
private theorem q53:meshPoint table 0 6 53:=by decide +kernel
theorem verified:interval table 0 6 48 6:=(concatenate (single q48) (concatenate (single q49) (concatenate (single q50) (concatenate (single q51) (concatenate (single q52) (single q53))))))
end AdS4CFT3.MellinOddKKSixthSpinTwelveNodes48
