import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # First radial spin-ten descendant subtraction, charges 32–37

This node certificate includes the complete q=0 ancestral row through
spin twelve; a leading-spin contour alone cannot justify a radial
primary. Only disjoint equations needed by the certified degree are
stored. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialNodes30
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 110000000
set_option maxRecDepth 220000
private theorem x30:meshPoint table 1 5 30:=by decide +kernel
private theorem x31:meshPoint table 1 5 31:=by decide +kernel
private theorem x32:meshPoint table 1 5 32:=by decide +kernel
private theorem x33:meshPoint table 1 5 33:=by decide +kernel
private theorem x34:meshPoint table 1 5 34:=by decide +kernel
private theorem x35:meshPoint table 1 5 35:=by decide +kernel
theorem verified:interval table 1 5 30 6:=(concatenate (single x30) (concatenate (single x31) (concatenate (single x32) (concatenate (single x33) (concatenate (single x34) (single x35))))))
end AdS4CFT3.MellinOddKKSixthFirstRadialNodes30
