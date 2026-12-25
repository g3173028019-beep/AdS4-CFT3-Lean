import AdS4CFT3.ThermalHairPolarUVOrderedRates
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Radial gauge density and its true asymptotic jet

The radial metric coefficient is D/S=1/F. Its positive square root is
the integrating factor for the radial-radial gauge equation. Both its
value and logarithmic derivative limits are derived from the finite-hair
Einstein equations. The background scalar second normal comes from the
original KG flux, not a formal differentiation of BF little-o data.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Real Set Filter
open scoped Topology

def radialWeight (D S : ℝ→ℝ) (r : ℝ) := sqrt (D r/S r)
def weightSlope (D S : ℝ→ℝ) (r : ℝ) := (deriv D r/D r-deriv S r/S r)/2

variable {g γ R : ℝ} {D S φ : ℝ→ℝ}

theorem radial_weight_jet (A : QPolarBackData g γ R D S φ) {r : ℝ} (e : R<r) :
    0<radialWeight D S r ∧ (radialWeight D S r)^2=D r/S r ∧
    HasDerivAt (radialWeight D S) (radialWeight D S r*weightSlope D S r) r := by
  have dp:=A.lapse r e;have sp:=A.speed r e
  have rat:=div_pos dp sp
  have wp:0<radialWeight D S r:=Real.sqrt_pos.mpr rat
  have sq:(radialWeight D S r)^2=D r/S r:=Real.sq_sqrt rat.le
  have j:=((A.lapseSmooth r e).hasDerivAt.fun_div (A.speedSmooth r e).hasDerivAt sp.ne').sqrt rat.ne'
  refine ⟨wp,sq,j.congr_deriv ?_⟩
  change _/(2*radialWeight D S r)=_
  apply (div_eq_iff (mul_ne_zero (by norm_num) wp.ne')).mpr
  unfold weightSlope
  field_simp [sp.ne',dp.ne'] at sq ⊢
  linear_combination (norm:=ring) (deriv S r*D r-deriv D r*S r)*sq

theorem radial_weight_limit (A : QPolarBackData g γ R D S φ) (F : Rates D S φ) :
    Tendsto (fun r=>r*radialWeight D S r) atTop (𝓝 1) := by
  have T: Tendsto (fun r : ℝ=>sqrt (D r/(S r/r^2))) atTop (𝓝 1):=by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp (F.lapse.div F.speed one_ne_zero)
  apply T.congr'
  filter_upwards [eventually_gt_atTop R] with r e
  have rp:=A.radius.trans e;have sp:=A.speed r e
  have W:=radial_weight_jet A e
  have q:D r/(S r/r^2)=(r*radialWeight D S r)^2:=by
    rw [mul_pow,W.2.1];field_simp [rp.ne',sp.ne']
  rw [q,Real.sqrt_sq (mul_nonneg rp.le W.1.le)]

theorem geometry_log_normals (A : QPolarBackData g γ R D S φ) (F : Rates D S φ) :
    Tendsto (fun r=>r*(deriv D r/D r)) atTop (𝓝 0) ∧
    Tendsto (fun r=>deriv S r/r) atTop (𝓝 2) ∧
    Tendsto (fun r=>r*weightSlope D S r) atTop (𝓝 (-1)) := by
  have d:Tendsto (fun r=>r*(deriv D r/D r)) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>γ*(r*deriv φ r)^2) atTop (𝓝 0) by simpa using (F.normal.pow 2).const_mul γ).congr'
    filter_upwards [eventually_gt_atTop R] with r e;rw [A.logLapse r e];ring
  have s:Tendsto (fun r=>deriv S r/r) atTop (𝓝 2):=by
    apply (show Tendsto (fun r=>qOrbitSlope D S r/r-(r*(deriv D r/D r))*(S r/r^2)) atTop (𝓝 2) by
      simpa only [zero_mul,sub_zero] using F.redshift.sub (d.mul F.speed)).congr'
    filter_upwards [eventually_gt_atTop R] with r e;unfold qOrbitSlope
    field_simp [(A.radius.trans e).ne',(A.lapse r e).ne'] <;> ring
  refine ⟨d,s,?_⟩
  apply (show Tendsto (fun r=> ((r*(deriv D r/D r))-(deriv S r/r)/(S r/r^2))/2) atTop (𝓝 (-1)) by
    simpa only [Pi.div_def,div_one,zero_sub,neg_div,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,div_self] using
      (d.sub (s.div F.speed one_ne_zero)).div_const 2).congr'
  filter_upwards [eventually_gt_atTop R] with r e;unfold weightSlope
  field_simp [(A.radius.trans e).ne',(A.lapse r e).ne',(A.speed r e).ne'] <;> ring

theorem true_scalar_second_normal (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (pp : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r) :
    Tendsto (fun r : ℝ=>r^3*deriv (deriv φ) r) atTop (𝓝 0) := by
  have N: Tendsto (fun r=>r^2*deriv φ r) atTop (𝓝 0):=F.normalFast.congr' (Eventually.of_forall (by intro r;ring))
  have V:Tendsto (fun r=>r*qPotentialD g (φ r)) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=> (-(9/4):ℝ)*(r*φ r)+g*(r*φ r)*(φ r)^2) atTop (𝓝 0) by
      simpa using (F.scalarFast.const_mul (-(9/4):ℝ)).add ((F.scalarFast.const_mul g).mul (F.scalar.pow 2))).congr'
    filter_upwards with r;unfold qPotentialD;ring
  have S1:=(geometry_log_normals A F).2.1
  apply (show Tendsto (fun r=>D r/(S r/r^2)*(r*qPotentialD g (φ r))-
      (2+(deriv S r/r)/(S r/r^2))*(r^2*deriv φ r)) atTop (𝓝 0) by
    simpa only [Pi.div_def,zero_sub,sub_zero,mul_zero] using
      (((F.lapse.div F.speed one_ne_zero).mul V).sub (((S1.div F.speed one_ne_zero).const_add 2).mul N))).congr'
  filter_upwards [eventually_gt_atTop R] with r e
  have p:=A.radius.trans e;have s:=A.speed r e
  have j:=(((hasDerivAt_id' r).fun_pow 2).fun_mul (A.speedSmooth r e).hasDerivAt).fun_mul (pp r e).hasDerivAt
  have eq:=j.unique (A.kg r e)
  dsimp only [Nat.reduceSub,pow_one,mul_one] at eq
  have sec:deriv (deriv φ) r=(D r*r^2*qPotentialD g (φ r)-(2*r*S r+r^2*deriv S r)*deriv φ r)/(r^2*S r):=by
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ p.ne') s.ne')).mpr
    linear_combination eq
  rw [sec];field_simp [p.ne',s.ne'] <;> ring

#print axioms geometry_log_normals
#print axioms true_scalar_second_normal
end AdS4CFT3.Scalar.Thermal.Polar.UV
