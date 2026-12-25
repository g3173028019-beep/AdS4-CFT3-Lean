import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # Leading-twist spin twelve: physical charge equations 38–43

The angular inversion retains all lower spin ancestors in the four-leg
Mack wave. This is one disjoint piece of the degree-65 residual
certificate, not a standalone all-charge match. -/
namespace AdS4CFT3.MellinOddKKSixthSpinTwelveNodes36
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 90000000
set_option maxRecDepth 200000
private theorem q36:meshPoint table 0 6 36:=by decide +kernel
private theorem q37:meshPoint table 0 6 37:=by decide +kernel
private theorem q38:meshPoint table 0 6 38:=by decide +kernel
private theorem q39:meshPoint table 0 6 39:=by decide +kernel
private theorem q40:meshPoint table 0 6 40:=by decide +kernel
private theorem q41:meshPoint table 0 6 41:=by decide +kernel
theorem verified:interval table 0 6 36 6:=(concatenate (single q36) (concatenate (single q37) (concatenate (single q38) (concatenate (single q39) (concatenate (single q40) (single q41))))))
end AdS4CFT3.MellinOddKKSixthSpinTwelveNodes36
