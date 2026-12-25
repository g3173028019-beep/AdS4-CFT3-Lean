import AdS4CFT3.MellinOddKKSixthR2Charges0
import AdS4CFT3.MellinOddKKSixthR2Charges4
import AdS4CFT3.MellinOddKKSixthR2Charges8
import AdS4CFT3.MellinOddKKSixthR2Charges12
import AdS4CFT3.MellinOddKKSixthR2Charges16
import AdS4CFT3.MellinOddKKSixthR2Charges20
import AdS4CFT3.MellinOddKKSixthR2Charges24
import AdS4CFT3.MellinOddKKSixthR2Charges28
import AdS4CFT3.MellinOddKKSixthR2Charges32
import AdS4CFT3.MellinOddKKSixthR2Charges36
import AdS4CFT3.MellinOddKKSixthR2Charges40
import AdS4CFT3.MellinOddKKSixthR2Charges44
import AdS4CFT3.MellinOddKKSixthR2Charges48
import AdS4CFT3.MellinOddKKSixthR2Charges52
import AdS4CFT3.MellinOddKKSixthR2Charges56
import AdS4CFT3.MellinOddKKSixthR2Charges60
import AdS4CFT3.MellinOddKKSixthR2Charges64
import AdS4CFT3.MellinOddKKSixthR2Charges68
import AdS4CFT3.MellinOddKKSixthR2Charges72
import AdS4CFT3.MellinOddKKSixthR2Charges76
import AdS4CFT3.MellinOddKKSixthR2Charges80
import AdS4CFT3.MellinOddKKSixthR2Charges84
import AdS4CFT3.MellinOddKKSixthR2Charges88
import AdS4CFT3.MellinOddKKUndividedWardScore
/-! # Sixth diagonal q=2, J=8: completed descendant source
The `source` premise contains only the separately archived p=3 and
p=47 point evaluations; all other nodes and the global accuracy of
the reconstructed degree are proved here. This statement precedes
upward substitution of the earlier physical primary sources. -/
namespace AdS4CFT3.MellinOddKKSixthR2Undivided
open MellinOddKKSixthTriangle (model table valuation)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate to_replays)
open MellinOddKKSixthFreshInputs (complete)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKUndividedWardScore (score certify)
open MellinOddKKTriangularReplay (cell)
set_option maxHeartbeats 280000000
set_option maxRecDepth 260000
theorem degree : (score model 2 4).cap=89 ∧ MellinChargeRayCertificate.boundary (score model 2 4)≤1 := by
  constructor <;> decide +kernel
theorem replay (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) :
    Replays table 2 4 90 :=
  to_replays (concatenate (MellinOddKKSixthR2Charges0.checked a b) (concatenate (MellinOddKKSixthR2Charges4.checked a b) (concatenate (MellinOddKKSixthR2Charges8.checked a b) (concatenate (MellinOddKKSixthR2Charges12.checked a b) (concatenate (MellinOddKKSixthR2Charges16.checked a b) (concatenate (MellinOddKKSixthR2Charges20.checked a b) (concatenate (MellinOddKKSixthR2Charges24.checked a b) (concatenate (MellinOddKKSixthR2Charges28.checked a b) (concatenate (MellinOddKKSixthR2Charges32.checked a b) (concatenate (MellinOddKKSixthR2Charges36.checked a b) (concatenate (MellinOddKKSixthR2Charges40.checked a b) (concatenate (MellinOddKKSixthR2Charges44.checked a b) (concatenate (MellinOddKKSixthR2Charges48.checked a b) (concatenate (MellinOddKKSixthR2Charges52.checked a b) (concatenate (MellinOddKKSixthR2Charges56.checked a b) (concatenate (MellinOddKKSixthR2Charges60.checked a b) (concatenate (MellinOddKKSixthR2Charges64.checked a b) (concatenate (MellinOddKKSixthR2Charges68.checked a b) (concatenate (MellinOddKKSixthR2Charges72.checked a b) (concatenate (MellinOddKKSixthR2Charges76.checked a b) (concatenate (MellinOddKKSixthR2Charges80.checked a b) (concatenate (MellinOddKKSixthR2Charges84.checked a b) (MellinOddKKSixthR2Charges88.checked a b)))))))))))))))))))))))
theorem source (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) {p:ℚ} (hp:1<p) :
    cell p (table p) 2 4=table p 2 4 :=
  certify model table valuation 2 4 90 degree.2 (degree.1.trans_lt (by decide)) (replay a b) hp
#print axioms source
end AdS4CFT3.MellinOddKKSixthR2Undivided
