import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # First radial spin-ten descendant subtraction, charges 26–31

This node certificate includes the complete q=0 ancestral row through
spin twelve; a leading-spin contour alone cannot justify a radial
primary. Only disjoint equations needed by the certified degree are
stored. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialNodes24
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 110000000
set_option maxRecDepth 220000
private theorem x24:meshPoint table 1 5 24:=by decide +kernel
private theorem x25:meshPoint table 1 5 25:=by decide +kernel
private theorem x26:meshPoint table 1 5 26:=by decide +kernel
private theorem x27:meshPoint table 1 5 27:=by decide +kernel
private theorem x28:meshPoint table 1 5 28:=by decide +kernel
private theorem x29:meshPoint table 1 5 29:=by decide +kernel
theorem verified:interval table 1 5 24 6:=(concatenate (single x24) (concatenate (single x25) (concatenate (single x26) (concatenate (single x27) (concatenate (single x28) (single x29))))))
end AdS4CFT3.MellinOddKKSixthFirstRadialNodes24
