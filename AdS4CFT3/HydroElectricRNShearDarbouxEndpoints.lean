import AdS4CFT3.HydroElectricRNShearDarbouxEquation
import AdS4CFT3.HydroElectricRNFourthBoundaryControl
/-!
# The Darboux source and current limits are physical tensor data

As r→∞ the RN time has a finite limit. The partner source is nonzero
and the partner current divided by that source is exactly the
vacuum-subtracted shear susceptibility divided by s². The potentially
divergent areal terms cancel *before* taking the limit.
-/
noncomputable section
set_option maxHeartbeats 360000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.Darboux
open AdS4CFT3.Scalar.Thermal

def timeOrigin (a:ℝ):ℝ:=time a 2+∫r in Ioi (2:ℝ),(speed a r)⁻¹
def boundaryPhase (a:ℝ) (s:ℂ):ℂ:=Complex.exp (s*(timeOrigin a:ℂ))
def m0 {a:ℝ} (hot:a<3) (s:ℂ):ℂ:=s*TensorModuli.source (rnAreal hot) s/boundaryPhase a s
def n0 {a:ℝ} (hot:a<3) (s:ℂ):ℂ:=vacuumSubtracted hot s/s^2*m0 hot s

theorem finite_time {a:ℝ} (an:0≤a) (hot:a<3):
    Tendsto (time a) atTop (𝓝 (timeOrigin a)):=by
  have I:IntegrableOn (fun r=>(speed a r)⁻¹) (Ioi (2:ℝ)):=by
    have B:IntegrableOn (fun r:ℝ=>2*r^(-2:ℝ)) (Ioi (2:ℝ)):=
      (integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) (by norm_num:(0:ℝ)<2)).const_mul 2
    have M:Measurable (fun r=>(speed a r)⁻¹):=by unfold speed poly;fun_prop
    apply B.mono' M.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r h
    have rr:2<r:=h;have rp:0<r:=by linarith
    have f:=half_outside an hot (one_div_pos.mpr rp).le ((div_le_div_iff₀ rp two_pos).mpr (by linarith : 1*2≤1*r))
    have u:=speed_positive hot (lt_trans (by norm_num:(1:ℝ)<2) rr)
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr u),Real.rpow_neg rp.le]
    norm_cast
    rw [←one_div,←div_eq_mul_inv];apply (div_le_div_iff₀ u (sq_pos_of_pos rp)).mpr
    rw [(speed_geometry rp a).1];nlinarith only [mul_le_mul_of_nonneg_left f.1 (sq_nonneg r)]
  have T:=(intervalIntegral_tendsto_integral_Ioi (2:ℝ) I tendsto_id).const_add (time a 2)
  apply T.congr';filter_upwards [eventually_ge_atTop (2:ℝ)] with r hr
  have jou (u:ℝ) (h:u∈Icc (2:ℝ) r):1<u:=lt_of_lt_of_le (by norm_num:(1:ℝ)<2) h.1
  have co:ContinuousOn (time a) (Icc (2:ℝ) r):=fun u h=>((regularity_clock hot).2.2 u (jou u h)).continuousAt.continuousWithinAt
  have d:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr co
    (fun u h=>(regularity_clock hot).2.2 u (lt_trans (by norm_num:(1:ℝ)<2) h.1))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr (I.mono_set Ioc_subset_Ioi_self))
  change time a 2+(∫u in (2:ℝ)..r,(speed a u)⁻¹)=time a r;linarith only [d]

theorem phase_end {a:ℝ} (an:0≤a) (hot:a<3) (s:ℂ):
    Tendsto (phase a s) atTop (𝓝 (boundaryPhase a s)):=
  ((Complex.continuous_ofReal.continuousAt.tendsto.comp (finite_time an hot)).const_mul s).cexp

theorem ratio_per_radius {a:ℝ} (an:0≤a) (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0):
    Tendsto (fun r:ℝ=>causalRatio hot r s/(r:ℂ)) atTop (𝓝 (s^2)):=by
  have X:Tendsto (fun r:ℝ=>(r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have D:=((flat_cutoff_limit an hot p nz).mul X).add_const (s^2)
  rw [mul_zero,zero_add] at D;apply D.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with r h
  change (causalRatio hot r s-s^2*(r:ℂ))*(r:ℂ)⁻¹+s^2=_
  field_simp [Complex.ofReal_ne_zero.mpr h.ne'] <;>ring

theorem warp_offset (a:ℝ):Tendsto (fun r:ℝ=>warp a r-r) atTop (𝓝 0):=by
  have X:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have F:=((X.pow 2).const_mul (-(1+a))).add ((X.pow 3).const_mul a)
  simp only [zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),mul_zero,add_zero] at F
  apply F.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  change -(1+a)*(r⁻¹)^2+a*(r⁻¹)^3=warp a r-r
  unfold warp;rw [(speed_geometry hr a).2];field_simp [hr.ne'] <;>ring

theorem end_data {a:ℝ} (an:0≤a) (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0):
    m0 hot s≠0 ∧ Tendsto (m hot s) atTop (𝓝 (m0 hot s)) ∧
      Tendsto (n hot s) atTop (𝓝 (n0 hot s)):=by
  let A:=TensorModuli.source (rnAreal hot) s
  have G:=retarded_pair hot p nz;have U:=ratio_per_radius an hot p nz
  have P:=phase_end an hot s;have pn:boundaryPhase a s≠0:=Complex.exp_ne_zero _
  have d:m0 hot s≠0:=div_ne_zero (mul_ne_zero nz G.1) pn
  have M:Tendsto (m hot s) atTop (𝓝 (m0 hot s)):=by
    have L:=((U.mul G.2.1).div_const s).div P pn
    change Tendsto _ _ (𝓝 (s^2*A/s/boundaryPhase a s)) at L
    rw [show s^2*A/s/boundaryPhase a s=m0 hot s by unfold m0;dsimp [A];field_simp [nz] <;>ring] at L
    apply L.congr';filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    change (causalRatio hot r s/(r:ℂ)*complexField hot s r)/s/phase a s r=m hot s r
    unfold causalRatio m Y
    field_simp [(no_retarded_source_zero hot p nz).2 r hr,nz,Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hr).ne',show phase a s r≠0 from Complex.exp_ne_zero _] <;>ring
  have Q:=(flat_cutoff_limit an hot p nz).div U (pow_ne_zero 2 nz)
  have W:=Complex.continuous_ofReal.continuousAt.tendsto.comp (warp_offset a)
  simp only [Complex.ofReal_zero] at W
  have H:=(((W.const_add s).add Q).mul M)
  change Tendsto _ _ (𝓝 ((s+0+flatStress hot s/s^2)*m0 hot s)) at H
  rw [show (s+0+flatStress hot s/s^2)*m0 hot s=n0 hot s by unfold n0 vacuumSubtracted;field_simp [nz] <;>ring] at H
  refine ⟨d,M,H.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),U.eventually_ne (pow_ne_zero 2 nz)] with r hr nn
  have H0:complexField hot s r≠0:=(no_retarded_source_zero hot p nz).2 r hr
  have F0:complexFlux hot s r≠0:=by intro e;apply nn;change causalRatio hot r s/(r:ℂ)=0;unfold causalRatio;rw [e,zero_div,zero_div]
  change (s+((warp a r-r:ℝ):ℂ)+(causalRatio hot r s-s^2*(r:ℂ))/(causalRatio hot r s/(r:ℂ)))*m hot s r=n hot s r
  unfold n m Yx Y causalRatio;push_cast
  field_simp [F0,H0,Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hr).ne',nz,show phase a s r≠0 from Complex.exp_ne_zero _] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.Darboux
