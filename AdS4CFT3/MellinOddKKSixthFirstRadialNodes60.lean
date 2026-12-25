import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # First radial spin-ten descendant subtraction, charges 62–67

This node certificate includes the complete q=0 ancestral row through
spin twelve; a leading-spin contour alone cannot justify a radial
primary. Only disjoint equations needed by the certified degree are
stored. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialNodes60
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 110000000
set_option maxRecDepth 220000
private theorem x60:meshPoint table 1 5 60:=by decide +kernel
private theorem x61:meshPoint table 1 5 61:=by decide +kernel
private theorem x62:meshPoint table 1 5 62:=by decide +kernel
private theorem x63:meshPoint table 1 5 63:=by decide +kernel
private theorem x64:meshPoint table 1 5 64:=by decide +kernel
private theorem x65:meshPoint table 1 5 65:=by decide +kernel
theorem verified:interval table 1 5 60 6:=(concatenate (single x60) (concatenate (single x61) (concatenate (single x62) (concatenate (single x63) (concatenate (single x64) (single x65))))))
end AdS4CFT3.MellinOddKKSixthFirstRadialNodes60
