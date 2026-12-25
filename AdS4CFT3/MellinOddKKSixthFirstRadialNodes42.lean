import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # First radial spin-ten descendant subtraction, charges 44–49

This node certificate includes the complete q=0 ancestral row through
spin twelve; a leading-spin contour alone cannot justify a radial
primary. Only disjoint equations needed by the certified degree are
stored. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialNodes42
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 110000000
set_option maxRecDepth 220000
private theorem x42:meshPoint table 1 5 42:=by decide +kernel
private theorem x43:meshPoint table 1 5 43:=by decide +kernel
private theorem x44:meshPoint table 1 5 44:=by decide +kernel
private theorem x45:meshPoint table 1 5 45:=by
  simp only [meshPoint,Nat.cast_one,Nat.cast_ofNat,show (45:ℚ)+2=47 by norm_num,show (45:ℕ)+2=47 by decide]
  exact MellinOddKKSixthHeldOutCharge.spin10
private theorem x46:meshPoint table 1 5 46:=by decide +kernel
private theorem x47:meshPoint table 1 5 47:=by decide +kernel
theorem verified:interval table 1 5 42 6:=(concatenate (single x42) (concatenate (single x43) (concatenate (single x44) (concatenate (single x45) (concatenate (single x46) (single x47))))))
end AdS4CFT3.MellinOddKKSixthFirstRadialNodes42
