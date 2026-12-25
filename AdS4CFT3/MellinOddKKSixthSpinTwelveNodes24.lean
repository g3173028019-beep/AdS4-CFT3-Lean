import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # Leading-twist spin twelve: physical charge equations 26–31

The angular inversion retains all lower spin ancestors in the four-leg
Mack wave. This is one disjoint piece of the degree-65 residual
certificate, not a standalone all-charge match. -/
namespace AdS4CFT3.MellinOddKKSixthSpinTwelveNodes24
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 90000000
set_option maxRecDepth 200000
private theorem q24:meshPoint table 0 6 24:=by decide +kernel
private theorem q25:meshPoint table 0 6 25:=by decide +kernel
private theorem q26:meshPoint table 0 6 26:=by decide +kernel
private theorem q27:meshPoint table 0 6 27:=by decide +kernel
private theorem q28:meshPoint table 0 6 28:=by decide +kernel
private theorem q29:meshPoint table 0 6 29:=by decide +kernel
theorem verified:interval table 0 6 24 6:=(concatenate (single q24) (concatenate (single q25) (concatenate (single q26) (concatenate (single q27) (concatenate (single q28) (single q29))))))
end AdS4CFT3.MellinOddKKSixthSpinTwelveNodes24
