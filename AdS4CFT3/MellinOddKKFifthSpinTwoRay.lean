import AdS4CFT3.MellinOddKKFifthSpinFourRay
import AdS4CFT3.MellinOddKKCompactDegreeCircuit
import AdS4CFT3.MellinOddKKFifthSpinTwoNodes0
import AdS4CFT3.MellinOddKKFifthSpinTwoNodes6
import AdS4CFT3.MellinOddKKFifthSpinTwoNodes12
import AdS4CFT3.MellinOddKKFifthSpinTwoNodes18
import AdS4CFT3.MellinOddKKFifthSpinTwoNodes24
import AdS4CFT3.MellinOddKKFifthSpinTwoNodes30
import AdS4CFT3.MellinOddKKFifthSpinTwoNodes36
import AdS4CFT3.MellinOddKKFifthSpinTwoNodes42
import AdS4CFT3.MellinOddKKFifthSpinTwoNodes48
import AdS4CFT3.MellinOddKKFifthSpinTwoNodes54
import AdS4CFT3.MellinOddKKFifthSpinTwoNodes60
import AdS4CFT3.MellinOddKKFifthSpinTwoNodes66
namespace AdS4CFT3.MellinOddKKFifthSpinTwoRay
open MellinOddKKCertifiedRowPrefix (interval concatenate to_replays)
open MellinOddKKFifthTriangle (table model)
open MellinOddKKCompactDegreeCircuit (residual)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKChargeReadout (spectrum)
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem mesh:Replays table 4 1 69:=to_replays (concatenate MellinOddKKFifthSpinTwoNodes0.verified (concatenate MellinOddKKFifthSpinTwoNodes6.verified (concatenate MellinOddKKFifthSpinTwoNodes12.verified (concatenate MellinOddKKFifthSpinTwoNodes18.verified (concatenate MellinOddKKFifthSpinTwoNodes24.verified (concatenate MellinOddKKFifthSpinTwoNodes30.verified (concatenate MellinOddKKFifthSpinTwoNodes36.verified (concatenate MellinOddKKFifthSpinTwoNodes42.verified (concatenate MellinOddKKFifthSpinTwoNodes48.verified (concatenate MellinOddKKFifthSpinTwoNodes54.verified (concatenate MellinOddKKFifthSpinTwoNodes60.verified MellinOddKKFifthSpinTwoNodes66.verified)))))))))))
theorem budget:(residual model 4 1).cap=68 ∧ MellinChargeRayCertificate.boundary (residual model 4 1)≤1:=by
  constructor <;> decide +kernel

theorem edge {p:ℚ} (hp:1<p):cell p (table p) 4 1=table p 4 1 :=
  MellinOddKKCompactDegreeCircuit.certified model table MellinOddKKFifthTriangle.valuation
    4 1 69 budget.2 (budget.1.trans_lt (by decide)) mesh hp

theorem all_prefix {p:ℚ} (hp:1<p) (i j:ℕ) (d:i+j=5) (ri:i≤4):cell p (table p) i j=table p i j := by
  rcases lt_or_eq_of_le ri with old|rfl
  · exact MellinOddKKFifthSpinFourRay.all_prefix hp i j d (by omega)
  · obtain rfl:j=1:=by omega
    exact edge hp

theorem primary {p:ℚ} (hp:1<p):spectrum p 4 1=table p 4 1 :=
  MellinOddKKFifthPrefixGeometry.realized hp (R:=4) (all_prefix hp) (by decide) (by decide)

#print axioms primary
end AdS4CFT3.MellinOddKKFifthSpinTwoRay
