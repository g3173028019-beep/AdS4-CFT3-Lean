import AdS4CFT3.HydroElectricRNShearUVRetardedDictionary
import AdS4CFT3.ThermalHairTensorModuliOrderedKubo
/-!
# The RN thermal-minus-vacuum tensor spectral weight

The relevant signed weight for a subtracted shear dispersion relation
is [ρ_T(ω)−ρ_vac(ω)]/ω, not the nonnegative *unsubtracted* absorption.
The horizon source formula identifies it on ω>0. Its apparent
division at the origin is removable: the full Jost threshold theorem
fixes its continuous extension to the unit shear viscosity.
-/
noncomputable section
set_option maxHeartbeats 315000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Scalar.Thermal

def spectralWeight {a:ℝ} (hot:a<3) (ω:ℝ):ℝ:=
  if ω=0 then 1 else (Complex.normSq (TensorModuli.source (rnAreal hot) (edge ω)))⁻¹-ω^2

theorem physical_spectral_weight {a ω:ℝ} (hot:a<3) (wp:0<ω):
    spectralWeight hot ω=(vacuumSubtracted hot (edge ω)).im/ω:=by
  rw [spectral_trace hot wp];unfold spectralWeight;rw [if_neg wp.ne']
  let n:=Complex.normSq (TensorModuli.source (rnAreal hot) (edge ω))
  change n⁻¹-ω^2=(ω/n-ω^3)/ω
  field_simp [wp.ne'] <;>ring

theorem threshold_source {a:ℝ} (hot:a<3):
    Tendsto (fun ω:ℝ=>TensorModuli.source (rnAreal hot) (edge ω)) (𝓝[≠]0) (𝓝 1):=
  (TensorModuli.metric_drive_threshold (rnAreal hot) (rnEnd hot) (fun _ _=>zero_le_one)).comp TensorModuli.real_freq_filter

theorem weight_at_origin {a:ℝ} (hot:a<3):
    Tendsto (spectralWeight hot) (𝓝[≠](0:ℝ)) (𝓝 1):=by
  have S:=Complex.continuous_normSq.continuousAt.tendsto.comp (threshold_source hot)
  rw [map_one] at S
  have W:Tendsto (fun w:ℝ=>w) (𝓝[≠]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have H:=(S.inv₀ one_ne_zero).sub (W.pow 2)
  simp only [inv_one,zero_pow (by decide : 2≠0),sub_zero] at H
  apply H.congr';filter_upwards [self_mem_nhdsWithin] with ω n
  change _=if ω=0 then _ else _;rw [if_neg (show ω≠0 from n)];rfl

theorem source_on_edge {a w:ℝ} (hot:a<3) (wn:w≠0):
    ContinuousAt (fun ω=>TensorModuli.source (rnAreal hot) (edge ω)) w:=by
  let A:=rnAreal hot;let U:=rnEnd hot
  have Z:Continuous edge:=by unfold edge;fun_prop
  have nz:edge w≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr wn) Complex.I_ne_zero
  have map:MapsTo edge univ Jost.retardedDomain:=by intro x _;simp [Jost.retardedDomain,edge]
  have H:=((Shear.strong_readouts_continuous A U 0).1.comp Z.continuousOn map).continuousAt
    (univ_mem:univ∈𝓝 w)
  exact ((continuousAt_const.div Z.continuousAt nz).mul H)

theorem weight_continuous {a:ℝ} (hot:a<3):Continuous (spectralWeight hot):=by
  apply continuous_iff_continuousAt.mpr;intro w
  by_cases h:w=0
  · subst w
    rw [continuousAt_iff_continuous_left_right]
    have src:=weight_at_origin hot;have val:spectralWeight hot 0=1:=by simp [spectralWeight]
    constructor
    · apply continuousWithinAt_Iio_iff_Iic.mp
      change Tendsto _ _ (𝓝 (spectralWeight hot 0));rw [val]
      exact src.mono_left (nhdsWithin_mono _ (fun x hx=>(show x<0 from hx).ne))
    · apply continuousWithinAt_Ioi_iff_Ici.mp
      change Tendsto _ _ (𝓝 (spectralWeight hot 0));rw [val]
      exact src.mono_left (nhdsWithin_mono _ (fun x hx=>(show 0<x from hx).ne'))
  · have p:(edge w).re=0:=by simp [edge]
    have n:edge w≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr h) Complex.I_ne_zero
    have s:Complex.normSq (TensorModuli.source (rnAreal hot) (edge w))≠0:=
      Complex.normSq_eq_zero.not.mpr (no_retarded_source_zero hot (le_of_eq p.symm) n).1
    have C:=((Complex.continuous_normSq.continuousAt.comp (source_on_edge hot h)).inv₀ s).sub (continuousAt_id.pow 2)
    apply C.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds h] with x hx using if_neg hx

def abelKernel (k ω:ℝ):ℝ:=k^2/(k^2+ω^2)
def abelIntegral {a:ℝ} (hot:a<3) (k:ℝ):ℝ:=(2/Real.pi)*∫ω in Ioi (0:ℝ),abelKernel k ω*spectralWeight hot ω

theorem kernel_bounds {k:ℝ} (kp:0<k) (ω:ℝ): 0≤abelKernel k ω ∧ abelKernel k ω≤1:=by
  unfold abelKernel;constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr;linarith only [sq_nonneg ω]

theorem kernel_limit (ω:ℝ):Tendsto (fun k:ℝ=>abelKernel k ω) atTop (𝓝 1):=by
  have X:=(tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul ω
  have S:=(X.pow 2).const_add 1
  simp only [mul_zero,zero_pow (by decide : 2≠0),add_zero] at S
  have R:=S.inv₀ one_ne_zero;rw [inv_one] at R
  apply R.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp
  change (1+(ω*k⁻¹)^2)⁻¹=abelKernel k ω
  unfold abelKernel;field_simp [kp.ne',show k^2+ω^2≠0 by positivity] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
