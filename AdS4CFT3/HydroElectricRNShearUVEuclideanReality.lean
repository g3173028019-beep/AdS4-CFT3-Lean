import AdS4CFT3.HydroElectricRNShearUVCausalResponse
import AdS4CFT3.HydroElectricRNShearUVAllPositive
/-!
# The positive Euclidean mode is the actual analytic retarded branch

The variational tensor calculation uses real fields; the full Jost
construction is complex. At a positive real Laplace frequency, the
real projection satisfies the same wave equation and the same *two*
ingoing tip traces. Strong ingoing uniqueness then proves that the
complex mode and momentum equal their real projections exactly.
-/
noncomputable section
set_option maxHeartbeats 360000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Scalar.Thermal

def liftField {a:ℝ} (hot:a<3) (k r:ℝ):ℂ:=(wave hot k r:ℂ)

theorem clock_is_real (a k r:ℝ):Jost.clockFactor (k:ℂ) (time a) r=(dampingFactor a k r:ℂ):=by
  unfold Jost.clockFactor dampingFactor;rw [←Complex.ofReal_mul,Complex.ofReal_exp]

theorem lift_momentum {a k r:ℝ} (hot:a<3) (kp:0<k) (hr:1<r):
    TensorModuli.momentum (speed a) (liftField hot k) r=(waveP hot k r:ℂ):=by
  have W:HasDerivAt (liftField hot k) (waveD hot k r:ℂ) r:=(real_radial_system hot kp hr).1.ofReal_comp
  unfold TensorModuli.momentum;rw [W.deriv]
  have n:0<speed a r:=speed_positive hot hr;have rp:=zero_lt_one.trans hr
  unfold waveD;push_cast
  field_simp [Complex.ofReal_ne_zero.mpr n.ne',Complex.ofReal_ne_zero.mpr rp.ne'] <;>ring

theorem lift_eom {a k:ℝ} (hot:a<3) (kp:0<k):
    TensorModuli.Wave 1 (speed a) (k:ℂ) (liftField hot k):=by
  constructor
  · exact fun r h=>(real_radial_system hot kp h).1.ofReal_comp.differentiableAt
  · intro r h
    have E:=((real_radial_system hot kp h).2.ofReal_comp)
    apply (E.congr_of_eventuallyEq ?_).congr_deriv
    · unfold wavePD liftField;push_cast;ring
    · filter_upwards [Ioi_mem_nhds h] with u hu using lift_momentum hot kp hu

theorem lift_tip {a k:ℝ} (hot:a<3) (kp:0<k):
    TensorModuli.Ingoing 1 (speed a) (time a) (k:ℂ) 1 (liftField hot k):=by
  have R:Tendsto (realEF hot k) (𝓝[>](1:ℝ)) (𝓝 1):=by
    change Tendsto (fun r=>(actualEF hot k r).re) _ _
    simpa only [Function.comp_def,Complex.one_re] using Complex.continuous_re.continuousAt.tendsto.comp (normalized_ingoing hot kp).1
  constructor
  · apply (show Tendsto (fun r=>(realEF hot k r:ℂ)) (𝓝[>](1:ℝ)) (𝓝 1) by
        simpa only [Function.comp_def,Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp R).congr'
    filter_upwards with r
    unfold liftField;rw [clock_is_real,actual_amplitude,Complex.ofReal_mul]
    have nn:((dampingFactor a k r:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    exact (mul_div_cancel_left₀ _ nn).symm
  · have S:=Complex.continuous_ofReal.continuousAt.tendsto.comp (momentum_ratio_limit hot kp)
    simp only [Complex.ofReal_one,one_pow,one_mul,mul_one]
    apply S.congr';filter_upwards [self_mem_nhdsWithin] with r hr
    rw [clock_is_real,lift_momentum hot kp hr];change ((waveP hot k r/dampingFactor a k r:ℝ):ℂ)=_
    push_cast;rfl

theorem euclidean_is_retarded {a k r:ℝ} (hot:a<3) (kp:0<k) (hr:1<r):
    TensorModuli.incoming (rnAreal hot) (k:ℂ) r=(wave hot k r:ℂ) ∧
    TensorModuli.momentum (speed a) (TensorModuli.incoming (rnAreal hot) (k:ℂ)) r=(waveP hot k r:ℂ):=by
  have K:0≤(k:ℂ).re:=kp.le
  have N:(k:ℂ)≠0:=Complex.ofReal_ne_zero.mpr kp.ne'
  have L:=TensorModuli.incoming_solution_line (rnAreal hot) (fun _ _=>zero_le_one) K N (lift_eom hot kp) (lift_tip hot kp)
  have H (x:ℝ) (e:1<x):liftField hot k x=TensorModuli.incoming (rnAreal hot) (k:ℂ) x:=by simpa only [one_mul] using L x e
  have D:(liftField hot k)=ᶠ[𝓝 r]TensorModuli.incoming (rnAreal hot) (k:ℂ):=by
    filter_upwards [Ioi_mem_nhds hr] with x h using H x h
  refine ⟨(H r hr).symm,?_⟩
  rw [←lift_momentum hot kp hr];unfold TensorModuli.momentum;rw [D.deriv_eq]

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
