import AdS4CFT3.ThermalHairPolarUVLapseSecond
import AdS4CFT3.ThermalHairPolarOrderedBoundaryData

/-!
# The actual BF scalar forcing in the momentum Ward identity

The scalar canonical momentum alone diverges at the BF bound. Adding
the derivative of the local quadratic counterterm
(−3γ/2+γ/log(r/μ))φ² gives a finite product with the physical scalar
perturbation. The resulting source term is 2γ β_background α_wave,
with the background and wave logarithms cancelling before taking a limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Real
open scoped Topology

theorem StrongBF.normalized {μ : ℝ} (p : 0<μ) {v : ℝ→ℂ} {a b : ℂ} (V : StrongBF μ v a b) :
    Tendsto (fun r=>weighted v r/(qCutScaleLog μ r:ℂ)) atTop (𝓝 a) := by
  have l:=qBFLog_toTop p
  have inv:Tendsto (fun r : ℝ=>(qCutScaleLog μ r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp l)
  apply (show Tendsto (fun r=>(weighted v r-(qCutScaleLog μ r:ℂ)*a)*(qCutScaleLog μ r:ℂ)⁻¹+a) atTop (𝓝 a) by
    simpa only [mul_zero,zero_add] using (V.response.mul inv).add_const a).congr'
  filter_upwards [l.eventually (eventually_ne_atTop 0)] with r e
  field_simp [Complex.ofReal_ne_zero.mpr e] <;> ring

theorem StrongBF.radius_field {μ : ℝ} (p : 0<μ) {v : ℝ→ℂ} {a b : ℂ} (V : StrongBF μ v a b) :
    Tendsto (fun r : ℝ=>(r:ℂ)*v r) atTop (𝓝 0) := by
  have L:Tendsto (fun r=>((qCutScaleLog μ r:ℝ):ℂ)/((r^(1/2:ℝ):ℝ):ℂ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (bf_log_over_sqrt p)
  apply (show Tendsto (fun r=>weighted v r/(qCutScaleLog μ r:ℂ)*((qCutScaleLog μ r:ℂ)/((r^(1/2:ℝ):ℝ):ℂ))) atTop (𝓝 0) by
    simpa only [mul_zero] using (V.normalized p).mul L).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),(qBFLog_toTop p).eventually (eventually_ne_atTop 0)] with r rp l
  unfold weighted;rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add rp,Real.rpow_one];push_cast
  field_simp [Complex.ofReal_ne_zero.mpr l,Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos rp (1/2:ℝ)).ne'] <;> ring

theorem normal_minus_radius {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ) :
    Tendsto (fun r : ℝ=>(radialWeight D S r:ℂ)⁻¹-(r:ℂ)) atTop (𝓝 0) := by
  have s:=FirstJet.ofReal F.speed F.speedFast
  have x:=((inverse_root_first A F).mul s).rate
  apply (show Tendsto (fun r : ℝ=>(r:ℂ)*(normMixed D S r*((S r:ℂ)/(r:ℂ)^2)-1)) atTop (𝓝 0) by
    simpa using x).congr'
  filter_upwards [eventually_gt_atTop R] with r e;dsimp [normMixed]
  field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne',Complex.ofReal_ne_zero.mpr (A.speed r e).ne',
    Complex.ofReal_ne_zero.mpr (radial_weight_jet A e).1.ne'] <;> ring

def matterCounterSlope (γ μ : ℝ) (φ : ℝ→ℝ) (r : ℝ) := -3*γ*φ r+2*γ*φ r/qCutScaleLog μ r
def scalarWardSource (γ μ : ℝ) (D S φ : ℝ→ℝ) (v : ℝ→ℂ) (r : ℝ) :=
  (r:ℂ)^3*((-2*(γ:ℂ))*((deriv φ r:ℝ):ℂ)/(radialWeight D S r:ℂ)+(matterCounterSlope γ μ φ r:ℂ))*v r

theorem physical_scalar_Ward_source {g γ R μ : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) (p : 0<μ) {q : QBFTrace} (B : QBFScalarTraceAt μ φ q) {v : ℝ→ℂ} {a b : ℂ}
    (V : StrongBF μ v a b) : Tendsto (scalarWardSource γ μ D S φ v) atTop (𝓝 (2*(γ:ℂ)*(q.response:ℂ)*a)) := by
  have T:Tendsto (fun r=>((qBFScaledX φ r:ℂ)-(qCutScaleLog μ r:ℂ)*(q.source:ℂ))-
      (qCutScaleLog μ r:ℂ)*((qBFScaledY φ r:ℂ)-(q.source:ℂ))) atTop (𝓝 (q.response:ℂ)):=by
    have t:=B.response.sub B.slope
    have h:Tendsto (fun r=>qBFScaledX φ r-q.source*qCutScaleLog μ r-qCutScaleLog μ r*(qBFScaledY φ r-q.source)) atTop (𝓝 q.response):=by simpa only [sub_zero] using t
    apply ((Complex.continuous_ofReal.tendsto q.response).comp h).congr'
    filter_upwards with r;dsimp only [Function.comp_def];push_cast;ring
  have n:Tendsto (fun r : ℝ=>(r:ℂ)^2*((deriv φ r:ℝ):ℂ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_zero,pow_two,mul_assoc] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp F.normalFast
  have lhs:=((T.mul (V.normalized p)).const_mul (2*(γ:ℂ)))
  have err:=(((normal_minus_radius A F).mul n).mul (V.radius_field p)).const_mul (2*(γ:ℂ))
  apply (show Tendsto (fun r=>2*(γ:ℂ)*(((qBFScaledX φ r:ℂ)-(qCutScaleLog μ r:ℂ)*(q.source:ℂ))-
      (qCutScaleLog μ r:ℂ)*((qBFScaledY φ r:ℂ)-(q.source:ℂ)))*(weighted v r/(qCutScaleLog μ r:ℂ))-
      2*(γ:ℂ)*(((radialWeight D S r:ℂ)⁻¹-(r:ℂ))*((r:ℂ)^2*((deriv φ r:ℝ):ℂ))*((r:ℂ)*v r))) atTop
      (𝓝 (2*(γ:ℂ)*(q.response:ℂ)*a)) by
    simpa only [mul_zero,zero_mul,sub_zero,mul_assoc] using lhs.sub err).congr'
  filter_upwards [eventually_gt_atTop R,(qBFLog_toTop p).eventually (eventually_ne_atTop 0)] with r e l
  have ps:((r^(3/2:ℝ):ℝ):ℂ)^2=(r:ℂ)^3:=by exact_mod_cast qBFPowerSquare (A.radius.trans e)
  dsimp [scalarWardSource,matterCounterSlope,qBFScaledY,qBFScaledX,weighted]
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr l,Complex.ofReal_ne_zero.mpr (radial_weight_jet A e).1.ne']
  ring_nf;rw [ps];ring

#print axioms physical_scalar_Ward_source
end AdS4CFT3.Scalar.Thermal.Polar.UV
