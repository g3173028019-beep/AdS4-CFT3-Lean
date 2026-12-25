import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # Leading-twist spin twelve: physical charge equations 32–37

The angular inversion retains all lower spin ancestors in the four-leg
Mack wave. This is one disjoint piece of the degree-65 residual
certificate, not a standalone all-charge match. -/
namespace AdS4CFT3.MellinOddKKSixthSpinTwelveNodes30
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 90000000
set_option maxRecDepth 200000
private theorem q30:meshPoint table 0 6 30:=by decide +kernel
private theorem q31:meshPoint table 0 6 31:=by decide +kernel
private theorem q32:meshPoint table 0 6 32:=by decide +kernel
private theorem q33:meshPoint table 0 6 33:=by decide +kernel
private theorem q34:meshPoint table 0 6 34:=by decide +kernel
private theorem q35:meshPoint table 0 6 35:=by decide +kernel
theorem verified:interval table 0 6 30 6:=(concatenate (single q30) (concatenate (single q31) (concatenate (single q32) (concatenate (single q33) (concatenate (single q34) (single q35))))))
end AdS4CFT3.MellinOddKKSixthSpinTwelveNodes30
