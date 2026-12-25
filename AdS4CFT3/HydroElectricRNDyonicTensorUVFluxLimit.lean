import AdS4CFT3.HydroElectricRNDyonicTensorUVBootstrap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!
# The unsourced tensor has finite real holographic momentum

Once the exterior coupling improves H to O(r⁻⁵ᐟ²), the derivative of
the dressed momentum is absolutely integrable. Thus J has an actual
complex limit (not just a formal integration constant). Removing the
UV weight tends to the identity and r²H→0, so this is also the limit
of the unrenormalized EF canonical momentum. One last application
of the radial equation yields H=O(r⁻³), the physical stress-tensor
normalizable falloff in d=3. No near-boundary expansion is an input.
-/
noncomputable section
open Set Filter Real Complex MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV

lemma Envelope.vanish {F:ℝ→ℂ} {e:ℝ} (E:Envelope F e) (ne:e<0):
    Tendsto F atTop (𝓝 0):=by
  obtain ⟨M,m,B⟩:=E
  have power:Tendsto (fun r:ℝ=>r^e) atTop (𝓝 0):=by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr ne)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun r=>norm_nonneg (F r))) B
  simpa only [mul_zero] using power.const_mul M

lemma Envelope.of_limit {F:ℝ→ℂ} {j:ℂ} (L:Tendsto F atTop (𝓝 j)):Envelope F 0:=by
  refine ⟨‖j‖+1,by positivity,?_⟩
  filter_upwards [L.norm.eventually_lt_const (by linarith : ‖j‖<‖j‖+1)] with r h
  simpa only [Real.rpow_zero,mul_one] using h.le

theorem finite_primitive {F G:ℝ→ℂ} {e:ℝ} (exp:e< -1) (g:Envelope G e)
    (D:∀ᶠr in (atTop:Filter ℝ),HasDerivAt F (G r) r ∧ ContinuousAt G r):
    ∃L:ℂ,Tendsto F atTop (𝓝 L):=by
  obtain ⟨C,c,est⟩:=g
  obtain ⟨a,tail⟩:=eventually_atTop.1 ((D.and est).and (eventually_gt_atTop (0:ℝ)))
  have ap:0<a:=(tail a le_rfl).2
  have cg:ContinuousOn G (Ioi a):=fun x hx=>(tail x hx.le).1.1.2.continuousWithinAt
  have major:IntegrableOn (fun r:ℝ=>C*r^e) (Ioi a):=(integrableOn_Ioi_rpow_of_lt exp ap).const_mul C
  have integ:IntegrableOn G (Ioi a):=major.mono' (cg.aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr using (tail r hr.le).1.2)
  refine ⟨(∫r in Ioi a,G r)+F a,?_⟩
  have i:=intervalIntegral_tendsto_integral_Ioi a integ (tendsto_id (x:=(atTop:Filter ℝ)))
  have E:∀ᶠr in (atTop:Filter ℝ),(∫t in a..r,G t)+F a=F r:=by
    filter_upwards [eventually_ge_atTop a] with r ar
    have cG:ContinuousOn G (Icc a r):=fun x hx=>(tail x hx.1).1.1.2.continuousWithinAt
    have cF:ContinuousOn F (Icc a r):=fun x hx=>(tail x hx.1).1.1.1.continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ar cF
      (fun x hx=>(tail x hx.1.le).1.1.1) (cG.intervalIntegrable_of_Icc ar),sub_add_cancel]
  exact (i.add_const (F a)).congr' E

theorem bare_limit {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H)
    (uv:Tendsto H atTop (𝓝 0)):
    ∃A:ℂ,Tendsto (J h n b z H) atTop (𝓝 A) ∧Tendsto (flux h n b z H) atTop (𝓝 A) ∧Envelope H (-3):=by
  obtain ⟨field,source⟩:=zero_source_decay hp S uv
  have d:∀ᶠr in (atTop:Filter ℝ),HasDerivAt (J h n b z H) (Jprime h n b z H r) r ∧
      ContinuousAt (Jprime h n b z H) r:=by
    filter_upwards [flux_system hp S,weightD h n b z,eventually_gt_atTop h] with r eq W hr
    refine ⟨eq.1,?_⟩
    exact (((Complex.continuous_ofReal.continuousAt.const_mul (2*z)).mul W.continuousAt).mul (S r hr).1.continuousAt)
  obtain ⟨A,j⟩:=finite_primitive (by norm_num : -(3/2:ℝ)< -1) source d
  have hz:Envelope (fun r:ℝ=>(r:ℂ)^2*H r) (-(1/2:ℝ)):=by
    have b:∀ᶠr:ℝ in atTop,‖(r:ℂ)^2*H r‖≤1*r^(2:ℝ)*‖H r‖:=by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,Real.rpow_two,one_mul,le_rfl]
    convert field.weighted one_pos b using 1 <;>norm_num
  have p:=j.div (weight_one h n b z) one_ne_zero
  have V:=p.sub ((hz.vanish (by norm_num)).const_mul z)
  have F:flux h n b z H=fun r=>J h n b z H r/weight h n b z r-z*((r:ℂ)^2*H r):=by
    funext r;unfold flux J;field_simp [show weight h n b z r≠0 from Complex.exp_ne_zero _] <;>ring
  have final:Tendsto (flux h n b z H) atTop (𝓝 A):=by rw [F];simpa only [Pi.div_apply,div_one,mul_zero,sub_zero] using V
  have hD:∀ᶠr in (atTop:Filter ℝ),HasDerivAt H (deriv H r) r:=
    (eventually_gt_atTop h).mono (fun r hr=>(S r hr).1.hasDerivAt)
  have K:Envelope (deriv H) (-4):=by simpa only [add_zero] using (reciprocal_controls hp S).2 0 (Envelope.of_limit j)
  exact ⟨A,j,final,by convert primitive_decay hD K (by norm_num) uv using 1 <;>norm_num⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
