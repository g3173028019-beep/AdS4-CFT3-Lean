import AdS4CFT3.MellinOddKKSixthR5Charges0
import AdS4CFT3.MellinOddKKSixthR5Charges4
import AdS4CFT3.MellinOddKKSixthR5Charges8
import AdS4CFT3.MellinOddKKSixthR5Charges12
import AdS4CFT3.MellinOddKKSixthR5Charges16
import AdS4CFT3.MellinOddKKSixthR5Charges20
import AdS4CFT3.MellinOddKKSixthR5Charges24
import AdS4CFT3.MellinOddKKSixthR5Charges28
import AdS4CFT3.MellinOddKKSixthR5Charges32
import AdS4CFT3.MellinOddKKSixthR5Charges36
import AdS4CFT3.MellinOddKKSixthR5Charges40
import AdS4CFT3.MellinOddKKSixthR5Charges44
import AdS4CFT3.MellinOddKKSixthR5FixedEnvelope
import AdS4CFT3.MellinOddKKSixthShortMesh
/-! # Actual sixth-shell regular Ward identity q=5, J=2
The 45 mesh points are enough because all physical source terms
share a proved regular degree-44 numerator cap. Older p=3 and p=47
receipts are imported by the physical chain, not evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR5Undivided
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint concatenate to_replays)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKTriangularReplay (cell)
theorem replay (a:meshPoint table 5 1 1) (b:meshPoint table 5 1 45):Replays table 5 1 45:=
  to_replays (concatenate (MellinOddKKSixthR5Charges0.checked a b) (concatenate (MellinOddKKSixthR5Charges4.checked a b) (concatenate (MellinOddKKSixthR5Charges8.checked a b) (concatenate (MellinOddKKSixthR5Charges12.checked a b) (concatenate (MellinOddKKSixthR5Charges16.checked a b) (concatenate (MellinOddKKSixthR5Charges20.checked a b) (concatenate (MellinOddKKSixthR5Charges24.checked a b) (concatenate (MellinOddKKSixthR5Charges28.checked a b) (concatenate (MellinOddKKSixthR5Charges32.checked a b) (concatenate (MellinOddKKSixthR5Charges36.checked a b) (concatenate (MellinOddKKSixthR5Charges40.checked a b) (MellinOddKKSixthShortMesh.restrict (a:=1) (b:=4) (by decide) (MellinOddKKSixthR5Charges44.checked a b)))))))))))))
theorem source (a:meshPoint table 5 1 1) (b:meshPoint table 5 1 45) {p:ℚ} (hp:1<p):
    cell p (table p) 5 1=table p 5 1:=
  MellinOddKKSixthSharedDenominator.certify MellinOddKKSixthR5FixedEnvelope.bound (by decide : 44<45) (replay a b) hp
#print axioms source
end AdS4CFT3.MellinOddKKSixthR5Undivided
