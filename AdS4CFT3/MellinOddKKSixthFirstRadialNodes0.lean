import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # First radial spin-ten descendant subtraction, charges 2–7

This node certificate includes the complete q=0 ancestral row through
spin twelve; a leading-spin contour alone cannot justify a radial
primary. Only disjoint equations needed by the certified degree are
stored. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialNodes0
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
set_option maxHeartbeats 110000000
set_option maxRecDepth 220000
private theorem x0:meshPoint table 1 5 0:=by decide +kernel
private theorem x1:meshPoint table 1 5 1:=by
  simp only [meshPoint,Nat.cast_one,Nat.cast_ofNat,show (1:ℚ)+2=3 by norm_num,show (1:ℕ)+2=3 by decide]
  exact MellinOddKKSixthPhysicalSlice.spin10
private theorem x2:meshPoint table 1 5 2:=by decide +kernel
private theorem x3:meshPoint table 1 5 3:=by decide +kernel
private theorem x4:meshPoint table 1 5 4:=by decide +kernel
private theorem x5:meshPoint table 1 5 5:=by decide +kernel
theorem verified:interval table 1 5 0 6:=(concatenate (single x0) (concatenate (single x1) (concatenate (single x2) (concatenate (single x3) (concatenate (single x4) (single x5))))))
end AdS4CFT3.MellinOddKKSixthFirstRadialNodes0
