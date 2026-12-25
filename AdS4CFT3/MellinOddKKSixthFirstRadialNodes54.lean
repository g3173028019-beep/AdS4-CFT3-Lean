import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # First radial spin-ten descendant subtraction, charges 56–61

This node certificate includes the complete q=0 ancestral row through
spin twelve; a leading-spin contour alone cannot justify a radial
primary. Only disjoint equations needed by the certified degree are
stored. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialNodes54
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 110000000
set_option maxRecDepth 220000
private theorem x54:meshPoint table 1 5 54:=by decide +kernel
private theorem x55:meshPoint table 1 5 55:=by decide +kernel
private theorem x56:meshPoint table 1 5 56:=by decide +kernel
private theorem x57:meshPoint table 1 5 57:=by decide +kernel
private theorem x58:meshPoint table 1 5 58:=by decide +kernel
private theorem x59:meshPoint table 1 5 59:=by decide +kernel
theorem verified:interval table 1 5 54 6:=(concatenate (single x54) (concatenate (single x55) (concatenate (single x56) (concatenate (single x57) (concatenate (single x58) (single x59))))))
end AdS4CFT3.MellinOddKKSixthFirstRadialNodes54
