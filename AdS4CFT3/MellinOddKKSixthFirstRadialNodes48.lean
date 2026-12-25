import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # First radial spin-ten descendant subtraction, charges 50–55

This node certificate includes the complete q=0 ancestral row through
spin twelve; a leading-spin contour alone cannot justify a radial
primary. Only disjoint equations needed by the certified degree are
stored. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialNodes48
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 110000000
set_option maxRecDepth 220000
private theorem x48:meshPoint table 1 5 48:=by decide +kernel
private theorem x49:meshPoint table 1 5 49:=by decide +kernel
private theorem x50:meshPoint table 1 5 50:=by decide +kernel
private theorem x51:meshPoint table 1 5 51:=by decide +kernel
private theorem x52:meshPoint table 1 5 52:=by decide +kernel
private theorem x53:meshPoint table 1 5 53:=by decide +kernel
theorem verified:interval table 1 5 48 6:=(concatenate (single x48) (concatenate (single x49) (concatenate (single x50) (concatenate (single x51) (concatenate (single x52) (single x53))))))
end AdS4CFT3.MellinOddKKSixthFirstRadialNodes48
