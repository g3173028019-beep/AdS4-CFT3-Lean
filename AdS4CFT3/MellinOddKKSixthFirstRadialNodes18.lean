import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # First radial spin-ten descendant subtraction, charges 20–25

This node certificate includes the complete q=0 ancestral row through
spin twelve; a leading-spin contour alone cannot justify a radial
primary. Only disjoint equations needed by the certified degree are
stored. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialNodes18
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 110000000
set_option maxRecDepth 220000
private theorem x18:meshPoint table 1 5 18:=by decide +kernel
private theorem x19:meshPoint table 1 5 19:=by decide +kernel
private theorem x20:meshPoint table 1 5 20:=by decide +kernel
private theorem x21:meshPoint table 1 5 21:=by decide +kernel
private theorem x22:meshPoint table 1 5 22:=by decide +kernel
private theorem x23:meshPoint table 1 5 23:=by decide +kernel
theorem verified:interval table 1 5 18 6:=(concatenate (single x18) (concatenate (single x19) (concatenate (single x20) (concatenate (single x21) (concatenate (single x22) (single x23))))))
end AdS4CFT3.MellinOddKKSixthFirstRadialNodes18
