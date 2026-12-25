import AdS4CFT3.MellinOddKKSixthR3Charges0
import AdS4CFT3.MellinOddKKSixthR3Charges4
import AdS4CFT3.MellinOddKKSixthR3Charges8
import AdS4CFT3.MellinOddKKSixthR3Charges12
import AdS4CFT3.MellinOddKKSixthR3Charges16
import AdS4CFT3.MellinOddKKSixthR3Charges20
import AdS4CFT3.MellinOddKKSixthR3Charges24
import AdS4CFT3.MellinOddKKSixthR3Charges28
import AdS4CFT3.MellinOddKKSixthR3Charges32
import AdS4CFT3.MellinOddKKSixthR3Charges36
import AdS4CFT3.MellinOddKKSixthR3Charges40
import AdS4CFT3.MellinOddKKSixthR3Charges44
import AdS4CFT3.MellinOddKKSixthR3FixedEnvelope
import AdS4CFT3.MellinOddKKSixthShortMesh
/-! # Actual sixth-shell regular Ward identity q=3, J=6
The 47 mesh points are enough because all physical source terms
share a proved regular degree-46 numerator cap. Older p=3 and p=47
receipts are imported by the physical chain, not evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR3Undivided
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint concatenate to_replays)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKTriangularReplay (cell)
theorem replay (a:meshPoint table 3 3 1) (b:meshPoint table 3 3 45):Replays table 3 3 47:=
  to_replays (concatenate (MellinOddKKSixthR3Charges0.checked a b) (concatenate (MellinOddKKSixthR3Charges4.checked a b) (concatenate (MellinOddKKSixthR3Charges8.checked a b) (concatenate (MellinOddKKSixthR3Charges12.checked a b) (concatenate (MellinOddKKSixthR3Charges16.checked a b) (concatenate (MellinOddKKSixthR3Charges20.checked a b) (concatenate (MellinOddKKSixthR3Charges24.checked a b) (concatenate (MellinOddKKSixthR3Charges28.checked a b) (concatenate (MellinOddKKSixthR3Charges32.checked a b) (concatenate (MellinOddKKSixthR3Charges36.checked a b) (concatenate (MellinOddKKSixthR3Charges40.checked a b) (MellinOddKKSixthShortMesh.restrict (a:=3) (b:=4) (by decide) (MellinOddKKSixthR3Charges44.checked a b)))))))))))))
theorem source (a:meshPoint table 3 3 1) (b:meshPoint table 3 3 45) {p:ℚ} (hp:1<p):
    cell p (table p) 3 3=table p 3 3:=
  MellinOddKKSixthSharedDenominator.certify MellinOddKKSixthR3FixedEnvelope.bound (by decide : 46<47) (replay a b) hp
#print axioms source
end AdS4CFT3.MellinOddKKSixthR3Undivided
