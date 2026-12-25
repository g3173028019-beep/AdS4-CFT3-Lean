import AdS4CFT3.MellinOddKKSixthSpinTwelveNodes0
import AdS4CFT3.MellinOddKKSixthSpinTwelveNodes6
import AdS4CFT3.MellinOddKKSixthSpinTwelveNodes12
import AdS4CFT3.MellinOddKKSixthSpinTwelveNodes18
import AdS4CFT3.MellinOddKKSixthSpinTwelveNodes24
import AdS4CFT3.MellinOddKKSixthSpinTwelveNodes30
import AdS4CFT3.MellinOddKKSixthSpinTwelveNodes36
import AdS4CFT3.MellinOddKKSixthSpinTwelveNodes42
import AdS4CFT3.MellinOddKKSixthSpinTwelveNodes48
import AdS4CFT3.MellinOddKKSixthSpinTwelveNodes54
import AdS4CFT3.MellinOddKKSixthSpinTwelveNodes60
import AdS4CFT3.MellinOddKKCompactDegreeCircuit
import AdS4CFT3.MellinOddKKFifthCompleteMatch
import AdS4CFT3.MellinOddKKCrossedContourThreshold
/-! # All-charge J=12: crossed Einstein threshold against explicit OPE inversion

The direct degree-and-pole calculation allows exactly 66 independent
external charges, including two previously validated physical inputs.
Inherited q+J/2≤5 data are not reevaluated. -/
namespace AdS4CFT3.MellinOddKKSixthSpinTwelveRay
open MellinOddKKSixthTriangle (table model spin12)
open MellinOddKKCompactDegreeCircuit (residual)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKCertifiedRowPrefix (concatenate to_replays)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKCrossedContourThreshold (step tower contour)
open MellinOddKKPrimaryExactProfile (C)
set_option maxHeartbeats 90000000
set_option maxRecDepth 240000
theorem samples:Replays table 0 6 66:=to_replays (concatenate MellinOddKKSixthSpinTwelveNodes0.verified (concatenate MellinOddKKSixthSpinTwelveNodes6.verified (concatenate MellinOddKKSixthSpinTwelveNodes12.verified (concatenate MellinOddKKSixthSpinTwelveNodes18.verified (concatenate MellinOddKKSixthSpinTwelveNodes24.verified (concatenate MellinOddKKSixthSpinTwelveNodes30.verified (concatenate MellinOddKKSixthSpinTwelveNodes36.verified (concatenate MellinOddKKSixthSpinTwelveNodes42.verified (concatenate MellinOddKKSixthSpinTwelveNodes48.verified (concatenate MellinOddKKSixthSpinTwelveNodes54.verified MellinOddKKSixthSpinTwelveNodes60.verified))))))))))
theorem degree:(residual model 0 6).cap=65 ∧ MellinChargeRayCertificate.boundary (residual model 0 6)≤1:=by
  constructor <;> decide +kernel

theorem edge {p:ℚ} (hp:1<p):cell p (table p) 0 6=table p 0 6:=
  MellinOddKKCompactDegreeCircuit.certified model table MellinOddKKSixthTriangle.valuation 0 6 66
    degree.2 (degree.1.trans_lt (by decide)) samples hp

theorem primary {p:ℚ} (hp:1<p):spectrum p 0 6=spin12 p :=by
  apply MellinOddKKCertifiedRowPrefix.step p 5 0 (MellinOddKKFifthTriangle.table p) (table p)
    (fun i j h=>MellinOddKKFifthCompleteMatch.source hp h) (MellinOddKKSixthTriangle.lower p)
    _ 0 6 (by decide) (by decide)
  intro i j e z;obtain rfl:i=0:=by omega
  obtain rfl:j=6:=by omega
  exact edge hp

theorem new_contour (b:ℕ):spectrum (oddCharge b) 0 6=C b 12/C b 0 :=by
  rw [primary (MellinOddKKResolvedMixingInvariants.regular b),contour]
  norm_num [spin12,tower,step,div_eq_mul_inv,mul_inv_rev,add_assoc] <;> ring

theorem complete_spin (b l:ℕ) (hl:l≤6):spectrum (oddCharge b) 0 l=C b (2*l)/C b 0 :=by
  rcases lt_or_eq_of_le hl with low|rfl
  · exact MellinOddKKCrossedContourThreshold.match_even b l (by omega)
  · exact new_contour b

#print axioms complete_spin
end AdS4CFT3.MellinOddKKSixthSpinTwelveRay
