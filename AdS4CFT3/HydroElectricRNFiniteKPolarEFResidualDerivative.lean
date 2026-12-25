import AdS4CFT3.HydroElectricRNFiniteKPolarEFMetricCoefficientDeriv
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMetricSecondTime
/-!
# True derivatives of the coupled EF invariant residuals

The direct time/radial Einstein equation uses derivatives of
both physical coupled wave residuals. The following calculus
identities connect these derivatives to the genuine invariant
fields, so the differentiated residuals vanish on actual
physical trajectories, not just on formally chosen jets.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

lemma alpha_derivative {A:EFReadoutInput} {u:ℝ} {vdd:ℂ}
    (J:EFMaxwellPointJets A u vdd):
    HasDerivAt (fun x=>(A.b x).α) (invariantAlphaD (A.b u)) u:=by
  have D:=(((J.fD.const_mul (8*A.a)).fun_div J.HD J.H0).const_add A.K)
  apply D.congr_deriv
  unfold invariantAlphaD
  dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K]
  field_simp [J.H0] <;>ring

lemma beta_derivative {A:EFReadoutInput} {u:ℝ} {φddd vdd:ℂ}
    (J:EFMetricPointJets A u φddd vdd):
    HasDerivAt (fun x=>(A.b x).β) (invariantBetaD (A.b u)) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have P:=(((x.const_mul A.K).fun_add J.fpD).neg).fun_div J.HD J.H0
  have Q:=(((J.fD.fun_mul J.HdD).const_mul (2:ℂ))).fun_div
    (J.HD.pow 2) (pow_ne_zero 2 J.H0)
  have D:=P.fun_add Q
  have E:(fun y=>(A.b y).β)=ᶠ[𝓝 u] fun y:ℝ=>
    -(A.K*(y:ℂ)+(A.b y).fp)/A.H y+
      2*(A.f y*(A.b y).Hd)/(A.H y)^2:=by
    filter_upwards [] with y
    unfold Background.β
    dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency,EFReadoutInput.j]
    ring
  apply (D.congr_of_eventuallyEq E).congr_deriv
  unfold invariantBetaD
  simp only [Pi.pow_apply,Pi.neg_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
  dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K]
  field_simp [J.H0] <;>ring

lemma efPResidual_deriv {A:EFReadoutInput} {u:ℝ} {φddd vdd:ℂ}
    (J:EFMetricPointJets A u φddd vdd):
    HasDerivAt (fun x=>efPResidual (A.b x) A.k (A.j x))
      (efPResidualD (A.b u) A.k (A.j u) φddd) u:=by
  have P:=J.fD.fun_mul J.phiddD
  have Q:=(J.fpD.sub_const (2*A.s)).fun_mul J.phidD
  have V:=((alpha_derivative J.toEFMaxwellPointJets).fun_add (J.HdD.fun_mul (beta_derivative J))).fun_mul J.phiD
  have W:=((beta_derivative J).const_mul (4:ℂ)).fun_mul J.vD
  have D:=((P.fun_add Q).fun_sub V).fun_sub W
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · unfold efPResidualD
    dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency,EFReadoutInput.j]
    ring
  · filter_upwards [] with y
    unfold efPResidual
    rfl

lemma efVResidual_deriv {A:EFReadoutInput} {u:ℝ} {φddd vddd:ℂ} {W:ℝ→ℂ}
    (J:EFMetricPointJets A u φddd (W u)) (WD:HasDerivAt W vddd u):
    HasDerivAt (fun x=>efVResidual (A.b x) A.k (A.j x) (W x))
      (efVResidualD (A.b u) A.k (A.j u) (W u) vddd) u:=by
  have P:=J.fD.fun_mul WD
  have Q:=(J.fpD.sub_const (2*A.s)).fun_mul J.vdD
  have V:=(alpha_derivative J.toEFMaxwellPointJets).fun_mul J.vD
  have Z:=(((J.HD.fun_mul (beta_derivative J)).fun_add J.fpD).sub_const (2*A.s)).const_mul A.a
  have B:=Z.fun_mul J.phiD
  have E:=(J.fD.const_mul (2*A.a)).fun_mul J.phidD
  have D:=(((P.fun_add Q).fun_sub V).fun_sub B).fun_sub E
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · unfold efVResidualD
    dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency,EFReadoutInput.j]
    ring
  · filter_upwards [] with y
    unfold efVResidual
    rfl

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
