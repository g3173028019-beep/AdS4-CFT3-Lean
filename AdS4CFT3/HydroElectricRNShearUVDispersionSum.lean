import AdS4CFT3.HydroElectricRNShearUVSpectralMeasure
/-!
# What follows from the standard once-subtracted tensor dispersion input

The form of the dispersion relation is recorded as an explicit
hypothesis, not an axiom or a consequence of the positive-real-axis
asymptotic alone. All quantities substituted into it are the actual
normalized RN solution. The Abel sum is forced without absolute
convergence of the bare signed weight. To remove the regulator only
large-real-frequency integrability remains; the origin is regular.
-/
noncomputable section
set_option maxHeartbeats 320000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Scalar.Thermal

structure OnceSubtracted (F:ℂ→ℂ) (D:ℝ→ℝ):Prop where
  finite : ∀k,0<k→IntegrableOn (fun w=>abelKernel k w*D w) (Ioi 0)
  spectral : ∀k:ℝ,0<k→(F (k:ℂ)).re-(F 0).re=(2/Real.pi)*∫w in Ioi (0:ℝ),abelKernel k w*D w

theorem static_contact_removed {a:ℝ} (hot:a<3):vacuumSubtracted hot 0=0:=by
  unfold vacuumSubtracted flatStress heightStress
  rw [TensorModuli.origin_value];norm_num

theorem abel_value {a k:ℝ} (an:0≤a) (hot:a<3) (kp:0<k)
    (S:OnceSubtracted (vacuumSubtracted hot) (spectralWeight hot)):
    abelIntegral hot k=boundaryValue a k:=by
  have h:=S.spectral _ kp
  rw [analytic_equals_euclidean an hot kp,static_contact_removed hot,Complex.ofReal_re,Complex.zero_re,sub_zero] at h
  exact h.symm

theorem abel_shear_sum {a:ℝ} (an:0≤a) (hot:a<3)
    (S:OnceSubtracted (vacuumSubtracted hot) (spectralWeight hot)):
    Tendsto (abelIntegral hot) atTop (𝓝 (3*DC.energy a/8)) ∧
    Tendsto (fun k=>k*(3*DC.energy a/8-abelIntegral hot k)) atTop (𝓝 a) ∧
    ∀ᶠ k:ℝ in atTop,|abelIntegral hot k-(3*DC.energy a/8-a/k)|≤325/k^3:=by
  have P:=rn_measured_asymptotic an hot
  have H:3*DC.energy a/8=uvCoefficient a:=by unfold uvCoefficient DC.energy;ring
  refine ⟨P.2.1.congr' ?_,?_,?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp using (abel_value an hot kp S).symm
  · have K:=P.2.2.neg;rw [neg_neg] at K
    apply K.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp
    rw [abel_value an hot kp S];ring
  · filter_upwards [eventually_gt_atTop (0:ℝ),cubic_remainder an hot] with k kp b
    rwa [abel_value an hot kp S,H]

theorem ordinary_if_integrable {a:ℝ} (an:0≤a) (hot:a<3)
    (S:OnceSubtracted (vacuumSubtracted hot) (spectralWeight hot))
    (uv:IntegrableOn (spectralWeight hot) (Ioi 0)):
    (∫ω in Ioi (0:ℝ),spectralWeight hot ω)=3*Real.pi*DC.energy a/16:=by
  let D:=spectralWeight hot
  have limit:Tendsto (fun k:ℝ=>∫ω in Ioi (0:ℝ),abelKernel k ω*D ω) atTop (𝓝 (∫ω in Ioi (0:ℝ),D ω)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun ω=>|D ω|)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp using (S.finite k kp).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp
      filter_upwards with ω
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (kernel_bounds kp ω).1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (kernel_bounds kp ω).2 (abs_nonneg (D ω))
    · exact uv.abs
    · filter_upwards with ω;simpa only [one_mul] using (kernel_limit ω).mul_const (D ω)
  have U:=(abel_shear_sum an hot S).1
  have d:(2/Real.pi)*(∫ω in Ioi (0:ℝ),D ω)=3*DC.energy a/8:=tendsto_nhds_unique (limit.const_mul _) U
  field_simp [Real.pi_ne_zero] at d
  change (∫ω in Ioi (0:ℝ),D ω)=_
  linarith only [d]

theorem ordinary_tail_criterion {a L:ℝ} (an:0≤a) (hot:a<3) (lp:0<L)
    (S:OnceSubtracted (vacuumSubtracted hot) (spectralWeight hot))
    (tail:IntegrableOn (spectralWeight hot) (Ioi L)):
    (∫ω in Ioi (0:ℝ),spectralWeight hot ω)=3*Real.pi*DC.energy a/16:=by
  apply ordinary_if_integrable an hot S
  rw [←Ioc_union_Ioi_eq_Ioi lp.le];apply IntegrableOn.union _ tail
  exact (weight_continuous hot).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
