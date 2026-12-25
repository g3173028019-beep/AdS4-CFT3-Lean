import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # First radial spin-ten descendant subtraction, charges 68–73

This node certificate includes the complete q=0 ancestral row through
spin twelve; a leading-spin contour alone cannot justify a radial
primary. Only disjoint equations needed by the certified degree are
stored. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialNodes66
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 110000000
set_option maxRecDepth 220000
private theorem x66:meshPoint table 1 5 66:=by decide +kernel
private theorem x67:meshPoint table 1 5 67:=by decide +kernel
private theorem x68:meshPoint table 1 5 68:=by decide +kernel
private theorem x69:meshPoint table 1 5 69:=by decide +kernel
private theorem x70:meshPoint table 1 5 70:=by decide +kernel
private theorem x71:meshPoint table 1 5 71:=by decide +kernel
theorem verified:interval table 1 5 66 6:=(concatenate (single x66) (concatenate (single x67) (concatenate (single x68) (concatenate (single x69) (concatenate (single x70) (single x71))))))
end AdS4CFT3.MellinOddKKSixthFirstRadialNodes66
