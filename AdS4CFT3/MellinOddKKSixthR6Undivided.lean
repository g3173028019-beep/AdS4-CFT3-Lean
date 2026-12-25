import AdS4CFT3.MellinOddKKSixthR6Charges0
import AdS4CFT3.MellinOddKKSixthR6Charges4
import AdS4CFT3.MellinOddKKSixthR6Charges8
import AdS4CFT3.MellinOddKKSixthR6Charges12
import AdS4CFT3.MellinOddKKSixthR6Charges16
import AdS4CFT3.MellinOddKKSixthR6Charges20
import AdS4CFT3.MellinOddKKSixthR6Charges24
import AdS4CFT3.MellinOddKKSixthR6Charges28
import AdS4CFT3.MellinOddKKSixthR6Charges32
import AdS4CFT3.MellinOddKKSixthR6Charges36
import AdS4CFT3.MellinOddKKSixthR6Charges40
import AdS4CFT3.MellinOddKKSixthR6FixedEnvelope
import AdS4CFT3.MellinOddKKSixthShortMesh
/-! # Actual sixth-shell regular Ward identity q=6, J=0
The 44 mesh points are enough because all physical source terms
share a proved regular degree-43 numerator cap. Older p=3 and p=47
receipts are imported by the physical chain, not evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR6Undivided
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint concatenate to_replays)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKTriangularReplay (cell)
theorem replay (a:meshPoint table 6 0 1) (b:meshPoint table 6 0 45):Replays table 6 0 44:=
  to_replays (concatenate (MellinOddKKSixthR6Charges0.checked a b) (concatenate (MellinOddKKSixthR6Charges4.checked a b) (concatenate (MellinOddKKSixthR6Charges8.checked a b) (concatenate (MellinOddKKSixthR6Charges12.checked a b) (concatenate (MellinOddKKSixthR6Charges16.checked a b) (concatenate (MellinOddKKSixthR6Charges20.checked a b) (concatenate (MellinOddKKSixthR6Charges24.checked a b) (concatenate (MellinOddKKSixthR6Charges28.checked a b) (concatenate (MellinOddKKSixthR6Charges32.checked a b) (concatenate (MellinOddKKSixthR6Charges36.checked a b) (MellinOddKKSixthR6Charges40.checked a b)))))))))))
theorem source (a:meshPoint table 6 0 1) (b:meshPoint table 6 0 45) {p:ℚ} (hp:1<p):
    cell p (table p) 6 0=table p 6 0:=
  MellinOddKKSixthSharedDenominator.certify MellinOddKKSixthR6FixedEnvelope.bound (by decide : 43<44) (replay a b) hp
#print axioms source
end AdS4CFT3.MellinOddKKSixthR6Undivided
