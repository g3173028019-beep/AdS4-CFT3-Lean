import AdS4CFT3.HydroElectricRNShearPhysicalDispersion
import AdS4CFT3.HydroElectricRNShearPhysicalKuboGerm
/-!
# An inverse-frequency moment measures the charged shear relaxation coefficient

Subtracting the *actual* area viscosity removes the infrared singularity.
The UV sum rule is not sufficient for this inverse moment: one also
needs second-order control of the same boundary response at the origin.
The finite-anchor formula provides the regulator, independently of the
directional high-frequency expansion.
-/
noncomputable section
set_option maxHeartbeats 390000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.HydroGerm
open Relax Relax.Kernel

def inverseMoment {a:ℝ} (hot:a<3) (ω:ℝ):ℝ:=(1-spectralWeight hot ω)/ω^2
def hydroRadius {a:ℝ} (hot:a<3):ℝ:=1/(2*(1+cost hot))

theorem hydro_radius_pos {a:ℝ} (hot:a<3):0<hydroRadius hot:=by unfold hydroRadius cost;positivity
theorem small_anchor {a ω:ℝ} (hot:a<3) (w:ω≤hydroRadius hot):ω*cost hot≤1/2:=by
  have c:0≤cost hot:=by unfold cost;positivity
  have d:0<1+cost hot:=by positivity
  trans hydroRadius hot*cost hot
  · exact mul_le_mul_of_nonneg_right w c
  · unfold hydroRadius;rw [one_div,inv_mul_eq_div];apply (div_le_div_iff₀ (by positivity) two_pos).mpr;linarith

theorem low_k_quotient {a:ℝ} (an:0≤a) (hot:a<3):
    Tendsto (fun k:ℝ=>(k-boundaryValue a k)/k^2) (𝓝[>]0) (𝓝 (ChargeCoefficient.value a)):=by
  have id:Tendsto (fun k:ℝ=>k) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have r:=id.const_mul (cubicConstant hot);rw [mul_zero] at r
  rw [Metric.tendsto_nhds];intro ε ep
  filter_upwards [Ioo_mem_nhdsGT (hydro_radius_pos hot),r.eventually_lt_const ep] with k hk hsmall
  have kp:=hk.1
  have E:=full_kubo_bound an hot (s:=(k:ℂ)) kp.le (Complex.ofReal_ne_zero.mpr kp.ne')
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos kp] using small_anchor hot hk.2.le)
  rw [analytic_equals_euclidean an hot kp,←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_sub,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos kp] at E
  rw [Real.dist_eq]
  calc |(k-boundaryValue a k)/k^2-ChargeCoefficient.value a|=
        |-(boundaryValue a k-(k-ChargeCoefficient.value a*k^2))/k^2|:=by
          congr 1;field_simp [kp.ne'] <;>ring
       _=|boundaryValue a k-(k-ChargeCoefficient.value a*k^2)|/k^2:=by
         rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg k)]
       _≤(cubicConstant hot*k^3)/k^2:=div_le_div_of_nonneg_right E (sq_nonneg k)
       _<ε:=by convert hsmall using 1 <;>field_simp [kp.ne'] <;>ring

theorem inverse_weight_integrable {a:ℝ} (an:0≤a) (hot:a<3):
    IntegrableOn (inverseMoment hot) (Ioi 0):=by
  let δ:=hydroRadius hot
  have dp:0<δ:=hydro_radius_pos hot
  have meas:Measurable (inverseMoment hot):=(measurable_const.sub (weight_continuous hot).measurable).div (measurable_id.pow_const 2)
  have head:IntegrableOn (inverseMoment hot) (Ioc 0 δ):=by
    have cap:IntegrableOn (fun _:ℝ=>cubicConstant hot) (Ioc 0 δ):=integrableOn_const (by finiteness)
    apply cap.mono' meas.aestronglyMeasurable;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with ω pos
    have h:=spectral_origin_quadratic an hot pos.1 (small_anchor hot pos.2)
    rw [Real.norm_eq_abs,inverseMoment,abs_div,abs_of_nonneg (sq_nonneg ω),abs_sub_comm 1 (spectralWeight hot ω)]
    exact (div_le_iff₀ (sq_pos_of_pos pos.1)).mpr h
  have wI:IntegrableOn (spectralWeight hot) (Ioi δ):=
    (physical_shear_sum an hot).1.mono_set (Ioi_subset_Ioi dp.le)
  have i1:IntegrableOn (fun x:ℝ=>x^(-2:ℝ)) (Ioi δ):=integrableOn_Ioi_rpow_of_lt (by norm_num) dp
  have m:=i1.add (wI.abs.div_const (δ^2))
  have tail:IntegrableOn (inverseMoment hot) (Ioi δ):=by
    apply m.mono' meas.aestronglyMeasurable;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with ω h
    have wp:0<ω:=dp.trans h
    change ‖inverseMoment hot ω‖≤ω^(-2:ℝ)+|spectralWeight hot ω|/δ^2
    rw [Real.norm_eq_abs,inverseMoment,abs_div,abs_of_nonneg (sq_nonneg ω),Real.rpow_neg wp.le];norm_cast
    trans (1+|spectralWeight hot ω|)/ω^2
    · apply div_le_div_of_nonneg_right _ (sq_nonneg _);simpa only [abs_one] using abs_sub (1:ℝ) (spectralWeight hot ω)
    · rw [add_div,one_div];exact add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos dp) ((sq_le_sq₀ dp.le wp.le).mpr h.le))
  rw [←Ioc_union_Ioi_eq_Ioi dp.le];exact head.union tail

theorem regulated_inverse {a k:ℝ} (an:0≤a) (hot:a<3) (kp:0<k):
    (∫ω in Ioi (0:ℝ),(1-abelKernel k ω)*inverseMoment hot ω)=
      (Real.pi/2)*((k-boundaryValue a k)/k^2):=by
  have ini:=(measured_once_subtracted an hot).finite k kp
  have I:=abel_value an hot kp (measured_once_subtracted an hot)
  unfold abelIntegral at I
  have val:(∫ω in Ioi (0:ℝ),abelKernel k ω*spectralWeight hot ω)=Real.pi/2*boundaryValue a k:=by
    field_simp [Real.pi_ne_zero] at I ⊢;linarith only [I]
  have eq:EqOn (fun ω=>(1-abelKernel k ω)*inverseMoment hot ω)
      (fun ω=>(abelKernel k ω-abelKernel k ω*spectralWeight hot ω)/k^2) (Ioi 0):=by
    intro ω wp;dsimp only;unfold abelKernel inverseMoment
    have n:k^2+ω^2≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_pos kp) (sq_nonneg _)).ne'
    field_simp [kp.ne',(show 0<ω from wp).ne',n] <;>ring
  rw [setIntegral_congr_fun measurableSet_Ioi eq,integral_div,integral_sub (poisson_half kp).1 ini,(poisson_half kp).2,val]
  ring

theorem transport_inverse_sum {a:ℝ} (an:0≤a) (hot:a<3):
    (∫ω in Ioi (0:ℝ),inverseMoment hot ω)=(Real.pi/2)*ChargeCoefficient.value a:=by
  let W:=inverseMoment hot
  have I:=inverse_weight_integrable an hot
  have L:Tendsto (fun k:ℝ=>∫ω in Ioi (0:ℝ),(1-abelKernel k ω)*W ω) (𝓝[>]0) (𝓝 (∫ω in Ioi (0:ℝ),W ω)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun ω=>|W ω|)
    · filter_upwards with k
      have m:Measurable (fun x:ℝ=>1-abelKernel k x):=by unfold abelKernel;fun_prop
      exact m.aestronglyMeasurable.mul I.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with k kp
      filter_upwards with ω
      have b:=kernel_bounds (show 0<k from kp) ω
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr b.2)]
      exact (mul_le_mul_of_nonneg_right (by linarith only [b.1] : 1-abelKernel k ω≤1) (abs_nonneg _)).trans_eq (one_mul _)
    · exact I.abs
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with ω wp
      have d:ContinuousAt (fun k:ℝ=>abelKernel k ω) 0:=by unfold abelKernel;fun_prop (disch:=positivity [show 0<ω from wp])
      have co:ContinuousAt (fun k:ℝ=>(1-abelKernel k ω)*W ω) 0:=(continuousAt_const.sub d).mul continuousAt_const
      have h:=co.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
      simpa only [abelKernel,zero_pow (by decide : 2≠0),zero_div,sub_zero,one_mul] using h
  have E:=(low_k_quotient an hot).const_mul (Real.pi/2)
  exact tendsto_nhds_unique L (E.congr' (by filter_upwards [self_mem_nhdsWithin] with k kp using (regulated_inverse an hot kp).symm))

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.HydroGerm
