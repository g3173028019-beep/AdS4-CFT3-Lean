import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # First radial spin-ten descendant subtraction, charges 14–19

This node certificate includes the complete q=0 ancestral row through
spin twelve; a leading-spin contour alone cannot justify a radial
primary. Only disjoint equations needed by the certified degree are
stored. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialNodes12
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 110000000
set_option maxRecDepth 220000
private theorem x12:meshPoint table 1 5 12:=by decide +kernel
private theorem x13:meshPoint table 1 5 13:=by decide +kernel
private theorem x14:meshPoint table 1 5 14:=by decide +kernel
private theorem x15:meshPoint table 1 5 15:=by decide +kernel
private theorem x16:meshPoint table 1 5 16:=by decide +kernel
private theorem x17:meshPoint table 1 5 17:=by decide +kernel
theorem verified:interval table 1 5 12 6:=(concatenate (single x12) (concatenate (single x13) (concatenate (single x14) (concatenate (single x15) (concatenate (single x16) (single x17))))))
end AdS4CFT3.MellinOddKKSixthFirstRadialNodes12
