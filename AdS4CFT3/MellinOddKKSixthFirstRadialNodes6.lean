import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # First radial spin-ten descendant subtraction, charges 8–13

This node certificate includes the complete q=0 ancestral row through
spin twelve; a leading-spin contour alone cannot justify a radial
primary. Only disjoint equations needed by the certified degree are
stored. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialNodes6
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 110000000
set_option maxRecDepth 220000
private theorem x6:meshPoint table 1 5 6:=by decide +kernel
private theorem x7:meshPoint table 1 5 7:=by decide +kernel
private theorem x8:meshPoint table 1 5 8:=by decide +kernel
private theorem x9:meshPoint table 1 5 9:=by decide +kernel
private theorem x10:meshPoint table 1 5 10:=by decide +kernel
private theorem x11:meshPoint table 1 5 11:=by decide +kernel
theorem verified:interval table 1 5 6 6:=(concatenate (single x6) (concatenate (single x7) (concatenate (single x8) (concatenate (single x9) (concatenate (single x10) (single x11))))))
end AdS4CFT3.MellinOddKKSixthFirstRadialNodes6
