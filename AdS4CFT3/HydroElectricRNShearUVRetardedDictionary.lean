import AdS4CFT3.HydroElectricRNShearUVFlatTrace
import AdS4CFT3.HydroElectricRNShearUVEuclideanReality
import AdS4CFT3.ThermalHairTensorModuliKubo
/-!
# A single causal RN shear correlator: Euclidean UV and oscillatory absorption

The vacuum-subtracted analytic response is measured at the boundary,
not defined by interpolating its Euclidean asymptotic. Its positive
real Laplace values equal the real unit-source variational flux. The
imaginary frequency-axis boundary values give the exact normalized
horizon absorption minus the vacuum ω³ term. The real height contact
drops out of this spectral density. A dispersion contour is *not*
implied just by an expansion along the positive real Laplace axis.
-/
noncomputable section
set_option maxHeartbeats 380000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Scalar.Thermal

def vacuumCut (s:ℂ) (r:ℝ):ℂ:=s^2*(r:ℂ)^2/((r:ℂ)+s)

theorem pure_contact_limit {s:ℂ} (p:0≤s.re):
    Tendsto (fun r:ℝ=>s^2*(r:ℂ)-vacuumCut s r) atTop (𝓝 (s^3)):=by
  have V:=Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have H:Tendsto (fun r:ℝ=>1+s*(r:ℂ)⁻¹) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero,mul_zero,add_zero] using
      (V.const_mul s).const_add 1
  have D:=(tendsto_const_nhds (x:=s^3)).div H one_ne_zero;rw [div_one] at D
  apply D.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  have R:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have n:(r:ℂ)+s≠0:=by intro h;have z:=congrArg Complex.re h;simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at z;linarith only [rp,p,z]
  have den:1+s*(r:ℂ)⁻¹=((r:ℂ)+s)/(r:ℂ):=by field_simp [R]
  change s^3/(1+s*(r:ℂ)⁻¹)=_
  rw [den];unfold vacuumCut;field_simp [R,n] <;>ring

theorem physical_causal_limit {a:ℝ} (an:0≤a) (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0):
    Tendsto (fun r:ℝ=>causalRatio hot r s-vacuumCut s r) atTop (𝓝 (vacuumSubtracted hot s)):=by
  have H:=(flat_cutoff_limit an hot p nz).add (pure_contact_limit p)
  exact H.congr' (.of_forall (fun r=>by dsimp only;ring))

theorem real_causal_ratio {a k r:ℝ} (hot:a<3) (kp:0<k) (hr:1<r):
    causalRatio hot r (k:ℂ)=(waveP hot k r/wave hot k r:ℝ):=by
  have nz:(k:ℂ)≠0:=Complex.ofReal_ne_zero.mpr kp.ne'
  have F (x:ℝ) (h:1<x):complexField hot (k:ℂ) x=liftField hot k x:=
    (actual_transfer hot kp.le nz h).trans (euclidean_is_retarded hot kp h).1
  have D:complexField hot (k:ℂ)=ᶠ[𝓝 r]liftField hot k:=by
    filter_upwards [Ioi_mem_nhds hr] with t e using F t e
  have P:complexFlux hot (k:ℂ) r=(waveP hot k r:ℂ):=by
    rw [←lift_momentum hot kp hr];unfold complexFlux Jost.momentum Jost.principal TensorModuli.momentum
    push_cast;rw [D.deriv_eq]
  unfold causalRatio;rw [P,F r hr];push_cast;rfl

theorem analytic_equals_euclidean {a k:ℝ} (an:0≤a) (hot:a<3) (kp:0<k):
    vacuumSubtracted hot (k:ℂ)=(boundaryValue a k:ℂ):=by
  have L:=physical_causal_limit an hot (show 0≤(k:ℂ).re from kp.le) (Complex.ofReal_ne_zero.mpr kp.ne')
  have I:Tendsto (fun r:ℝ=>1/r) atTop (𝓝[>]0):=by simpa only [one_div] using (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))
  have K:=Complex.continuous_ofReal.continuousAt.tendsto.comp ((physical_continuum an hot kp).comp I)
  apply tendsto_nhds_unique L (K.congr' ?_)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r h
  change ((physicalSubtracted hot k (1/r):ℝ):ℂ)=_
  unfold physicalSubtracted dirichletToNeumann;rw [one_div_one_div,real_causal_ratio hot kp h]
  have rp:=zero_lt_one.trans h;have n:0<r+k:=by positivity
  unfold vacuumCut;push_cast
  have r0:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have w:(r:ℂ)+k≠0:=by exact_mod_cast n.ne'
  field_simp [r0,w] <;>ring

theorem analytic_subtracted {a:ℝ} (hot:a<3) {s:ℂ} (p:0<s.re):
    AnalyticAt ℂ (vacuumSubtracted hot) s:=by
  exact ((retarded_analytic hot p).1.add ((analyticAt_id.pow 2).mul analyticAt_const)).add (analyticAt_id.pow 3)

def edge (ω:ℝ):ℂ:=(ω:ℂ)*Complex.I
theorem spectral_trace {a ω:ℝ} (hot:a<3) (wp:0<ω):
    (vacuumSubtracted hot (edge ω)).im=ω/Complex.normSq (TensorModuli.source (rnAreal hot) (edge ω))-ω^3:=by
  have a:(edge ω).re=0:=by simp [edge]
  have b:(edge ω).im=ω:=by simp [edge]
  have H:=(retarded_edge hot a (b.symm ▸ wp)).2.1
  unfold vacuumSubtracted flatStress;rw [Complex.add_im,Complex.add_im,H,b]
  simp [edge,Complex.mul_re,Complex.mul_im,pow_succ];ring

theorem analytic_uv_coefficients {a:ℝ} (an:0≤a) (hot:a<3):
    Tendsto (fun k:ℝ=>vacuumSubtracted hot (k:ℂ)) atTop (𝓝 ((3*DC.energy a/8:ℝ):ℂ)) ∧
    Tendsto (fun k:ℝ=>(k:ℂ)*(vacuumSubtracted hot (k:ℂ)-((3*DC.energy a/8:ℝ):ℂ))) atTop (𝓝 (-(a:ℂ))) :=by
  have T:=rn_measured_asymptotic an hot
  constructor
  · apply (Complex.continuous_ofReal.continuousAt.tendsto.comp T.2.1).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp using (analytic_equals_euclidean an hot kp).symm
  · have h:=Complex.continuous_ofReal.continuousAt.tendsto.comp T.2.2
    rw [Complex.ofReal_neg] at h;apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp
    rw [analytic_equals_euclidean an hot kp];change ((k*(boundaryValue a k-3*DC.energy a/8):ℝ):ℂ)=_;push_cast;rfl

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
