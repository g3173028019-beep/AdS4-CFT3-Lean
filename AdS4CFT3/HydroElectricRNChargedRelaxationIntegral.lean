import AdS4CFT3.HydroElectricRNTensorMomentIdentity
import AdS4CFT3.HydroElectricRNNeutralRelaxationValue
/-!
# The finite-charge RN tensor relaxation integral at fixed nonzero temperature

The second-order moment of the regular tensor kernel is real and is reduced
to the elementary radial integrand below at each subextremal a=Q². This does
not extrapolate the finite-frequency expansion to extremality.
-/
noncomputable section
set_option maxHeartbeats 290000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.ChargeCoefficient
open Kernel Moment

def weight (a u:ℝ) := (1+u^2)*(1-a*u)/Tensor.regularizer a u
def value (a:ℝ) := ∫u in (0:ℝ)..1,weight a u

theorem charge_formula {a:ℝ} (hot:a<3):
    DC.lift (op hot (seed hot)) 0=(value a:ℂ) := by
  rw [projected_operator hot];unfold value;rw [←intervalIntegral.integral_ofReal,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr;intro u hu;rw [uIcc_of_le zero_le_one] at hu
  change -((1+(u:ℂ)^2)*(-(1-(a:ℂ)*((DC.clip u:ℝ):ℂ))/((Tensor.regularizer a (DC.clip u):ℝ):ℂ)))=(weight a u:ℝ)
  rw [DC.clip_val hu];unfold weight;push_cast;ring

theorem at_neutral : value 0=Neutral.coefficient := by
  exact_mod_cast ((charge_formula (show (0:ℝ)<3 by norm_num)).symm.trans Neutral.neutral_coefficient)

theorem continuous_weight {a:ℝ} (hot:a<3):ContinuousOn (weight a) (Icc (0:ℝ) 1) := by
  have N:Continuous (fun u:ℝ=>(1+u^2)*(1-a*u)):=by fun_prop
  have D:Continuous (Tensor.regularizer a):=by unfold Tensor.regularizer;fun_prop
  exact N.continuousOn.div D.continuousOn (fun u hu=>(Tensor.regularizer_positive hot hu).ne')

theorem formed_slope {a u:ℝ} (hot:a<3) (hu:u∈Icc (0:ℝ) 1) :
    HasDerivAt (fun b:ℝ=>weight b u)
      (-(1+u^2)*u*(1+u)/(Tensor.regularizer a u)^2) a := by
  have X:=hasDerivAt_id' a
  have Y:HasDerivAt (fun b:ℝ=>1-b*u) (-u) a:=by apply ((X.mul_const u).const_sub 1).congr_deriv;ring
  have Z:HasDerivAt (fun b:ℝ=>Tensor.regularizer b u) (-u^3) a:=by
    apply ((X.mul_const (u^3)).const_sub (1+u+u^2)).congr_deriv;ring
  apply ((Y.const_mul (1+u^2)).fun_div Z (Tensor.regularizer_positive hot hu).ne').congr_deriv
  unfold Tensor.regularizer;ring

/-- The fixed-charge coefficient stays separate from RN thermodynamic
derivatives: a finite difference directly displays its microscopic weight. -/
theorem finite_difference {a b u:ℝ} (ah:a<3) (bh:b<3) (hu:u∈Icc (0:ℝ) 1):
    weight b u-weight a u=
      -(b-a)*(1+u^2)*u*(1+u)/(Tensor.regularizer a u*Tensor.regularizer b u) := by
  unfold weight;field_simp [(Tensor.regularizer_positive ah hu).ne',(Tensor.regularizer_positive bh hu).ne']
  unfold Tensor.regularizer;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.ChargeCoefficient
