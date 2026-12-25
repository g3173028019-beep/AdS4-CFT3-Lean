import AdS4CFT3.MellinOddKKSixthR4Charges0
import AdS4CFT3.MellinOddKKSixthR4Charges4
import AdS4CFT3.MellinOddKKSixthR4Charges8
import AdS4CFT3.MellinOddKKSixthR4Charges12
import AdS4CFT3.MellinOddKKSixthR4Charges16
import AdS4CFT3.MellinOddKKSixthR4Charges20
import AdS4CFT3.MellinOddKKSixthR4Charges24
import AdS4CFT3.MellinOddKKSixthR4Charges28
import AdS4CFT3.MellinOddKKSixthR4Charges32
import AdS4CFT3.MellinOddKKSixthR4Charges36
import AdS4CFT3.MellinOddKKSixthR4Charges40
import AdS4CFT3.MellinOddKKSixthR4Charges44
import AdS4CFT3.MellinOddKKSixthR4FixedEnvelope
import AdS4CFT3.MellinOddKKSixthShortMesh
/-! # Actual sixth-shell regular Ward identity q=4, J=4
The 46 mesh points are enough because all physical source terms
share a proved regular degree-45 numerator cap. Older p=3 and p=47
receipts are imported by the physical chain, not evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR4Undivided
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint concatenate to_replays)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKTriangularReplay (cell)
theorem replay (a:meshPoint table 4 2 1) (b:meshPoint table 4 2 45):Replays table 4 2 46:=
  to_replays (concatenate (MellinOddKKSixthR4Charges0.checked a b) (concatenate (MellinOddKKSixthR4Charges4.checked a b) (concatenate (MellinOddKKSixthR4Charges8.checked a b) (concatenate (MellinOddKKSixthR4Charges12.checked a b) (concatenate (MellinOddKKSixthR4Charges16.checked a b) (concatenate (MellinOddKKSixthR4Charges20.checked a b) (concatenate (MellinOddKKSixthR4Charges24.checked a b) (concatenate (MellinOddKKSixthR4Charges28.checked a b) (concatenate (MellinOddKKSixthR4Charges32.checked a b) (concatenate (MellinOddKKSixthR4Charges36.checked a b) (concatenate (MellinOddKKSixthR4Charges40.checked a b) (MellinOddKKSixthShortMesh.restrict (a:=2) (b:=4) (by decide) (MellinOddKKSixthR4Charges44.checked a b)))))))))))))
theorem source (a:meshPoint table 4 2 1) (b:meshPoint table 4 2 45) {p:ℚ} (hp:1<p):
    cell p (table p) 4 2=table p 4 2:=
  MellinOddKKSixthSharedDenominator.certify MellinOddKKSixthR4FixedEnvelope.bound (by decide : 45<46) (replay a b) hp
#print axioms source
end AdS4CFT3.MellinOddKKSixthR4Undivided
