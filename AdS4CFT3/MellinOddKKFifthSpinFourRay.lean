import AdS4CFT3.MellinOddKKFifthSpinSixRay
import AdS4CFT3.MellinOddKKCompactDegreeCircuit
import AdS4CFT3.MellinOddKKFifthSpinFourNodes0
import AdS4CFT3.MellinOddKKFifthSpinFourNodes6
import AdS4CFT3.MellinOddKKFifthSpinFourNodes12
import AdS4CFT3.MellinOddKKFifthSpinFourNodes18
import AdS4CFT3.MellinOddKKFifthSpinFourNodes24
import AdS4CFT3.MellinOddKKFifthSpinFourNodes30
import AdS4CFT3.MellinOddKKFifthSpinFourNodes36
import AdS4CFT3.MellinOddKKFifthSpinFourNodes42
import AdS4CFT3.MellinOddKKFifthSpinFourNodes48
import AdS4CFT3.MellinOddKKFifthSpinFourNodes54
import AdS4CFT3.MellinOddKKFifthSpinFourNodes60
import AdS4CFT3.MellinOddKKFifthSpinFourNodes66
namespace AdS4CFT3.MellinOddKKFifthSpinFourRay
open MellinOddKKCertifiedRowPrefix (interval concatenate to_replays)
open MellinOddKKFifthTriangle (table model)
open MellinOddKKCompactDegreeCircuit (residual)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKChargeReadout (spectrum)
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem mesh:Replays table 3 2 70:=to_replays (concatenate MellinOddKKFifthSpinFourNodes0.verified (concatenate MellinOddKKFifthSpinFourNodes6.verified (concatenate MellinOddKKFifthSpinFourNodes12.verified (concatenate MellinOddKKFifthSpinFourNodes18.verified (concatenate MellinOddKKFifthSpinFourNodes24.verified (concatenate MellinOddKKFifthSpinFourNodes30.verified (concatenate MellinOddKKFifthSpinFourNodes36.verified (concatenate MellinOddKKFifthSpinFourNodes42.verified (concatenate MellinOddKKFifthSpinFourNodes48.verified (concatenate MellinOddKKFifthSpinFourNodes54.verified (concatenate MellinOddKKFifthSpinFourNodes60.verified MellinOddKKFifthSpinFourNodes66.verified)))))))))))
theorem budget:(residual model 3 2).cap=69 ∧ MellinChargeRayCertificate.boundary (residual model 3 2)≤1:=by
  constructor <;> decide +kernel

theorem edge {p:ℚ} (hp:1<p):cell p (table p) 3 2=table p 3 2 :=
  MellinOddKKCompactDegreeCircuit.certified model table MellinOddKKFifthTriangle.valuation
    3 2 70 budget.2 (budget.1.trans_lt (by decide)) mesh hp

theorem all_prefix {p:ℚ} (hp:1<p) (i j:ℕ) (d:i+j=5) (ri:i≤3):cell p (table p) i j=table p i j := by
  rcases lt_or_eq_of_le ri with old|rfl
  · exact MellinOddKKFifthSpinSixRay.all_prefix hp i j d (by omega)
  · obtain rfl:j=2:=by omega
    exact edge hp

theorem primary {p:ℚ} (hp:1<p):spectrum p 3 2=table p 3 2 :=
  MellinOddKKFifthPrefixGeometry.realized hp (R:=3) (all_prefix hp) (by decide) (by decide)

#print axioms primary
end AdS4CFT3.MellinOddKKFifthSpinFourRay
