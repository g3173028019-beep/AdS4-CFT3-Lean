import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # First radial spin-ten descendant subtraction, charges 74–79

This node certificate includes the complete q=0 ancestral row through
spin twelve; a leading-spin contour alone cannot justify a radial
primary. Only disjoint equations needed by the certified degree are
stored. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialNodes72
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 110000000
set_option maxRecDepth 220000
private theorem x72:meshPoint table 1 5 72:=by decide +kernel
private theorem x73:meshPoint table 1 5 73:=by decide +kernel
private theorem x74:meshPoint table 1 5 74:=by decide +kernel
private theorem x75:meshPoint table 1 5 75:=by decide +kernel
private theorem x76:meshPoint table 1 5 76:=by decide +kernel
private theorem x77:meshPoint table 1 5 77:=by decide +kernel
theorem verified:interval table 1 5 72 6:=(concatenate (single x72) (concatenate (single x73) (concatenate (single x74) (concatenate (single x75) (concatenate (single x76) (single x77))))))
end AdS4CFT3.MellinOddKKSixthFirstRadialNodes72
