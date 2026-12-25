import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # First radial spin-ten descendant subtraction, charges 38–43

This node certificate includes the complete q=0 ancestral row through
spin twelve; a leading-spin contour alone cannot justify a radial
primary. Only disjoint equations needed by the certified degree are
stored. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialNodes36
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 110000000
set_option maxRecDepth 220000
private theorem x36:meshPoint table 1 5 36:=by decide +kernel
private theorem x37:meshPoint table 1 5 37:=by decide +kernel
private theorem x38:meshPoint table 1 5 38:=by decide +kernel
private theorem x39:meshPoint table 1 5 39:=by decide +kernel
private theorem x40:meshPoint table 1 5 40:=by decide +kernel
private theorem x41:meshPoint table 1 5 41:=by decide +kernel
theorem verified:interval table 1 5 36 6:=(concatenate (single x36) (concatenate (single x37) (concatenate (single x38) (concatenate (single x39) (concatenate (single x40) (single x41))))))
end AdS4CFT3.MellinOddKKSixthFirstRadialNodes36
