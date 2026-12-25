import AdS4CFT3.MellinOddKKSeventhSpinCharge3
import AdS4CFT3.MellinOddKKSeventhSpinCharge47
import AdS4CFT3.MellinOddKKCertifiedRowPrefix
/-! # Preserve the two already measured J=14 Ward equations on the shorter
regular mesh. The p=47 receipt is independent and is never forced
into an interpolation mesh that ends at a lower charge. -/
namespace AdS4CFT3.MellinOddKKSeventhLeadingMesh
open MellinOddKKSeventhSpinCandidates (candidate sourceTest)
open MellinOddKKCertifiedRowPrefix (meshPoint interval)
theorem point (k:ℕ) (raw:sourceTest (k+2) 0 7):meshPoint candidate 0 7 k:=by
  unfold sourceTest at raw;unfold meshPoint;push_cast at raw;exact raw
theorem three:meshPoint candidate 0 7 1:=point 1 MellinOddKKSeventhSpinCharge3.spin14
theorem fortySeven:meshPoint candidate 0 7 45:=point 45 MellinOddKKSeventhSpinCharge47.spin14
theorem singleton {k:ℕ} (p:meshPoint candidate 0 7 k):interval candidate 0 7 k 1:=by
  intro i
  have z:i.val=0:=by have:=i.isLt;omega
  simpa only [z,Nat.add_zero] using p
end AdS4CFT3.MellinOddKKSeventhLeadingMesh
