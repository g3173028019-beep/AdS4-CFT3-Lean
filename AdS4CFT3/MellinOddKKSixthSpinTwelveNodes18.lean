import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # Leading-twist spin twelve: physical charge equations 20–25

The angular inversion retains all lower spin ancestors in the four-leg
Mack wave. This is one disjoint piece of the degree-65 residual
certificate, not a standalone all-charge match. -/
namespace AdS4CFT3.MellinOddKKSixthSpinTwelveNodes18
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 90000000
set_option maxRecDepth 200000
private theorem q18:meshPoint table 0 6 18:=by decide +kernel
private theorem q19:meshPoint table 0 6 19:=by decide +kernel
private theorem q20:meshPoint table 0 6 20:=by decide +kernel
private theorem q21:meshPoint table 0 6 21:=by decide +kernel
private theorem q22:meshPoint table 0 6 22:=by decide +kernel
private theorem q23:meshPoint table 0 6 23:=by decide +kernel
theorem verified:interval table 0 6 18 6:=(concatenate (single q18) (concatenate (single q19) (concatenate (single q20) (concatenate (single q21) (concatenate (single q22) (single q23))))))
end AdS4CFT3.MellinOddKKSixthSpinTwelveNodes18
