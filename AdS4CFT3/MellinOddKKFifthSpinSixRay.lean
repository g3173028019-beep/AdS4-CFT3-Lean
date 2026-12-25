import AdS4CFT3.MellinOddKKFifthSpinEightRay
import AdS4CFT3.MellinOddKKCompactDegreeCircuit
import AdS4CFT3.MellinOddKKFifthSpinSixNodes0
import AdS4CFT3.MellinOddKKFifthSpinSixNodes6
import AdS4CFT3.MellinOddKKFifthSpinSixNodes12
import AdS4CFT3.MellinOddKKFifthSpinSixNodes18
import AdS4CFT3.MellinOddKKFifthSpinSixNodes24
import AdS4CFT3.MellinOddKKFifthSpinSixNodes30
import AdS4CFT3.MellinOddKKFifthSpinSixNodes36
import AdS4CFT3.MellinOddKKFifthSpinSixNodes42
import AdS4CFT3.MellinOddKKFifthSpinSixNodes48
import AdS4CFT3.MellinOddKKFifthSpinSixNodes54
import AdS4CFT3.MellinOddKKFifthSpinSixNodes60
import AdS4CFT3.MellinOddKKFifthSpinSixNodes66
namespace AdS4CFT3.MellinOddKKFifthSpinSixRay
open MellinOddKKCertifiedRowPrefix (interval concatenate to_replays)
open MellinOddKKFifthTriangle (table model)
open MellinOddKKCompactDegreeCircuit (residual)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKChargeReadout (spectrum)
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem mesh:Replays table 2 3 71:=to_replays (concatenate MellinOddKKFifthSpinSixNodes0.verified (concatenate MellinOddKKFifthSpinSixNodes6.verified (concatenate MellinOddKKFifthSpinSixNodes12.verified (concatenate MellinOddKKFifthSpinSixNodes18.verified (concatenate MellinOddKKFifthSpinSixNodes24.verified (concatenate MellinOddKKFifthSpinSixNodes30.verified (concatenate MellinOddKKFifthSpinSixNodes36.verified (concatenate MellinOddKKFifthSpinSixNodes42.verified (concatenate MellinOddKKFifthSpinSixNodes48.verified (concatenate MellinOddKKFifthSpinSixNodes54.verified (concatenate MellinOddKKFifthSpinSixNodes60.verified MellinOddKKFifthSpinSixNodes66.verified)))))))))))
theorem budget:(residual model 2 3).cap=70 ∧ MellinChargeRayCertificate.boundary (residual model 2 3)≤1:=by
  constructor <;> decide +kernel

theorem edge {p:ℚ} (hp:1<p):cell p (table p) 2 3=table p 2 3 :=
  MellinOddKKCompactDegreeCircuit.certified model table MellinOddKKFifthTriangle.valuation
    2 3 71 budget.2 (budget.1.trans_lt (by decide)) mesh hp

theorem all_prefix {p:ℚ} (hp:1<p) (i j:ℕ) (d:i+j=5) (ri:i≤2):cell p (table p) i j=table p i j := by
  rcases lt_or_eq_of_le ri with old|rfl
  · exact MellinOddKKFifthSpinEightRay.all_prefix hp i j d (by omega)
  · obtain rfl:j=3:=by omega
    exact edge hp

theorem primary {p:ℚ} (hp:1<p):spectrum p 2 3=table p 2 3 :=
  MellinOddKKFifthPrefixGeometry.realized hp (R:=2) (all_prefix hp) (by decide) (by decide)

#print axioms primary
end AdS4CFT3.MellinOddKKFifthSpinSixRay
