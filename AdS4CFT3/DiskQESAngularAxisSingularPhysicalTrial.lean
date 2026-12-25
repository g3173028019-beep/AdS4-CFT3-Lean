import AdS4CFT3.DiskQESAngularGalerkinUniformBallObstruction
import AdS4CFT3.DiskQESAngularRadialAffinePhysicalGraph

/-!
# An actual cubic-rim trial with integrable but unbounded axial scaled slope
The literal radial trial h(t,φ)=t³(1−t)^(1/4) is continuous
on the closed chart and has true C² interior jets. Its
actual derivative factors into a polynomial times
(1−t)^(-3/4). Consequently its exact true weighted energy
density has an integrable (1−t)^(-1/2) axial singularity,
while the pointwise scaled slope diverges. This is a
physical admissible competitor, not a putative smooth
or small-source QES solution.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def axisSingularRadialHeight (t : ℝ):ℝ:=t^3*(1-t)^(1/4:ℝ)

def axisSingularPhysicalTrial (t _φ : ℝ):ℝ:=axisSingularRadialHeight t

def axisSingularDerivativeCoefficient (t : ℝ):ℝ:=3*(1-t)-t/4

theorem axis_singular_radial_height_continuous : Continuous axisSingularRadialHeight := by
  unfold axisSingularRadialHeight
  exact (continuous_id.pow 3).mul ((continuous_const.sub continuous_id).rpow_const (by norm_num))

theorem axis_singular_radial_height_derivative {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt axisSingularRadialHeight
      (t^2*axisSingularDerivativeCoefficient t*(1-t)^(-(3/4:ℝ))) t := by
  have P:0<1-t:=sub_pos.mpr T.2
  have D:HasDerivAt (fun x:ℝ=>1-x) (-1) t:=by simpa using (hasDerivAt_id t).const_sub (1:ℝ)
  have A:=D.rpow_const (p:=(1/4:ℝ)) (Or.inl P.ne')
  unfold axisSingularRadialHeight
  apply ((hasDerivAt_pow 3 t).mul A).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub]
  rw [show (1/4:ℝ)-1= -(3/4:ℝ) by norm_num]
  have L:(1-t)^(1/4:ℝ)=(1-t)*(1-t)^(-(3/4:ℝ)):=by
    calc
      (1-t)^(1/4:ℝ)=(1-t)^(1+ -(3/4:ℝ)):=by norm_num
      _=_:=by rw [rpow_add P,rpow_one]
  rw [L]
  unfold axisSingularDerivativeCoefficient
  ring

theorem axis_singular_radial_trial_r {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial axisSingularPhysicalTrial t φ=
      t^2*axisSingularDerivativeCoefficient t*(1-t)^(-(3/4:ℝ)):=
  (axis_singular_radial_height_derivative T).deriv

theorem axis_singular_radial_trial_a (t φ : ℝ):
    graphAngular axisSingularPhysicalTrial t φ=0:=deriv_const _ _

theorem axis_singular_physical_trial_jets : InteriorGraphJets axisSingularPhysicalTrial := by
  constructor
  · intro t T φ
    exact (axis_singular_radial_height_derivative T).differentiableAt
  · intro t T φ
    exact differentiableAt_const _
  · intro t T φ
    have P:0<1-t:=sub_pos.mpr T.2
    have D:DifferentiableAt ℝ (fun x:ℝ=>x^2*axisSingularDerivativeCoefficient x*(1-x)^(-(3/4:ℝ))) t:=by
      unfold axisSingularDerivativeCoefficient
      fun_prop (disch:=exact Or.inl P.ne')
    apply D.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact axis_singular_radial_trial_r X φ
  · intro t T φ
    apply (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>axis_singular_radial_trial_a x φ
  · intro t T φ
    apply (differentiableAt_const (c:=t^2*axisSingularDerivativeCoefficient t*(1-t)^(-(3/4:ℝ)))).congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>axis_singular_radial_trial_r T x
  · intro t T φ
    apply (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>axis_singular_radial_trial_a t x

theorem axis_singular_radial_trial_energy_density {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    radialWeight t*(graphRadial axisSingularPhysicalTrial t φ)^2=
      (1+t)*t^2*(axisSingularDerivativeCoefficient t)^2*(1-t)^(-(1/2:ℝ)) := by
  have P:0<1-t:=sub_pos.mpr T.2
  rw [axis_singular_radial_trial_r T,mul_pow,mul_pow]
  rw [show ((1-t)^(-(3/4:ℝ)))^2=(1-t)^(-(3/2:ℝ)) by rw [sq,←rpow_add P];congr 1;ring]
  have E:(1-t)*(1-t)^(-(3/2:ℝ))=(1-t)^(-(1/2:ℝ)):=by
    calc
      _=(1-t)^(1:ℝ)*(1-t)^(-(3/2:ℝ)):=by rw [rpow_one]
      _=(1-t)^((1:ℝ)+ -(3/2:ℝ)):=(rpow_add P _ _).symm
      _=_:=by congr 1;ring
  unfold radialWeight ang
  rw [show 1-t^2=(1+t)*(1-t) by ring]
  rw [←E]
  field_simp [T.1.ne'] <;>ring

theorem axis_singular_radial_trial_scaled_slope_polynomial {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    sqrt (1-t)*(t^2*radialWeight t*(graphRadial axisSingularPhysicalTrial t φ)^2)=
      (1+t)*t^4*(axisSingularDerivativeCoefficient t)^2 := by
  have P:0<1-t:=sub_pos.mpr T.2
  rw [show t^2*radialWeight t*(graphRadial axisSingularPhysicalTrial t φ)^2=
      t^2*(radialWeight t*(graphRadial axisSingularPhysicalTrial t φ)^2) by ring,axis_singular_radial_trial_energy_density T]
  have E:sqrt (1-t)*(1-t)^(-(1/2:ℝ))=1:=by
    rw [sqrt_eq_rpow,←rpow_add P,show (1/2:ℝ)+ -(1/2:ℝ)=0 by ring,rpow_zero]
  calc
    _=(1+t)*t^4*(axisSingularDerivativeCoefficient t)^2*(sqrt (1-t)*(1-t)^(-(1/2:ℝ))) := by ring
    _=_:=by rw [E,mul_one]

#print axioms axis_singular_radial_height_derivative
#print axioms axis_singular_radial_trial_scaled_slope_polynomial
end AdS4CFT3.DiskQES.Angular
