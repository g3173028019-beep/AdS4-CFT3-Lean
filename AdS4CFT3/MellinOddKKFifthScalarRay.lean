import AdS4CFT3.MellinOddKKFifthSpinTwoRay
import AdS4CFT3.MellinOddKKCompactDegreeCircuit
import AdS4CFT3.MellinOddKKFifthScalarNodes0
import AdS4CFT3.MellinOddKKFifthScalarNodes6
import AdS4CFT3.MellinOddKKFifthScalarNodes12
import AdS4CFT3.MellinOddKKFifthScalarNodes18
import AdS4CFT3.MellinOddKKFifthScalarNodes24
import AdS4CFT3.MellinOddKKFifthScalarNodes30
import AdS4CFT3.MellinOddKKFifthScalarNodes36
import AdS4CFT3.MellinOddKKFifthScalarNodes42
import AdS4CFT3.MellinOddKKFifthScalarNodes48
import AdS4CFT3.MellinOddKKFifthScalarNodes54
import AdS4CFT3.MellinOddKKFifthScalarNodes60
import AdS4CFT3.MellinOddKKFifthScalarNodes66
namespace AdS4CFT3.MellinOddKKFifthScalarRay
open MellinOddKKCertifiedRowPrefix (interval concatenate to_replays)
open MellinOddKKFifthTriangle (table model)
open MellinOddKKCompactDegreeCircuit (residual)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKChargeReadout (spectrum)
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem mesh:Replays table 5 0 68:=to_replays (concatenate MellinOddKKFifthScalarNodes0.verified (concatenate MellinOddKKFifthScalarNodes6.verified (concatenate MellinOddKKFifthScalarNodes12.verified (concatenate MellinOddKKFifthScalarNodes18.verified (concatenate MellinOddKKFifthScalarNodes24.verified (concatenate MellinOddKKFifthScalarNodes30.verified (concatenate MellinOddKKFifthScalarNodes36.verified (concatenate MellinOddKKFifthScalarNodes42.verified (concatenate MellinOddKKFifthScalarNodes48.verified (concatenate MellinOddKKFifthScalarNodes54.verified (concatenate MellinOddKKFifthScalarNodes60.verified MellinOddKKFifthScalarNodes66.verified)))))))))))
theorem budget:(residual model 5 0).cap=67 ∧ MellinChargeRayCertificate.boundary (residual model 5 0)≤1:=by
  constructor <;> decide +kernel

theorem edge {p:ℚ} (hp:1<p):cell p (table p) 5 0=table p 5 0 :=
  MellinOddKKCompactDegreeCircuit.certified model table MellinOddKKFifthTriangle.valuation
    5 0 68 budget.2 (budget.1.trans_lt (by decide)) mesh hp

theorem all_prefix {p:ℚ} (hp:1<p) (i j:ℕ) (d:i+j=5) (ri:i≤5):cell p (table p) i j=table p i j := by
  rcases lt_or_eq_of_le ri with old|rfl
  · exact MellinOddKKFifthSpinTwoRay.all_prefix hp i j d (by omega)
  · obtain rfl:j=0:=by omega
    exact edge hp

theorem primary {p:ℚ} (hp:1<p):spectrum p 5 0=table p 5 0 :=
  MellinOddKKFifthPrefixGeometry.realized hp (R:=5) (all_prefix hp) (by decide) (by decide)

#print axioms primary
end AdS4CFT3.MellinOddKKFifthScalarRay
