import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # Leading-twist spin twelve: physical charge equations 62–67

The angular inversion retains all lower spin ancestors in the four-leg
Mack wave. This is one disjoint piece of the degree-65 residual
certificate, not a standalone all-charge match. -/
namespace AdS4CFT3.MellinOddKKSixthSpinTwelveNodes60
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 90000000
set_option maxRecDepth 200000
private theorem q60:meshPoint table 0 6 60:=by decide +kernel
private theorem q61:meshPoint table 0 6 61:=by decide +kernel
private theorem q62:meshPoint table 0 6 62:=by decide +kernel
private theorem q63:meshPoint table 0 6 63:=by decide +kernel
private theorem q64:meshPoint table 0 6 64:=by decide +kernel
private theorem q65:meshPoint table 0 6 65:=by decide +kernel
theorem verified:interval table 0 6 60 6:=(concatenate (single q60) (concatenate (single q61) (concatenate (single q62) (concatenate (single q63) (concatenate (single q64) (single q65))))))
end AdS4CFT3.MellinOddKKSixthSpinTwelveNodes60
