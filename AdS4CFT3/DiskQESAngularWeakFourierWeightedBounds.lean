import AdS4CFT3.DiskQESAngularWeakFourierMomentAE

/-!
# Genuine finite weighted energy of a projected periodic weak mode

Projection to a fixed actual angular phase maps L² on the
physical product chart into L² on its radial interval.
The measured real Cauchy–Schwarz inequality on the full angular
circle gives an integrable bound, without assuming a
classical Fourier decomposition, pointwise convergence of
the original L² graph, or identifying a Fourier sum with
that graph. Applying this to the weighted gradient gives
the finite physical radial and angular mode energies once
their one-dimensional classical representatives are known.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def fullCircleVolume : Measure ℝ:=volume.restrict (Ioc (0:ℝ) (2*π))
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem full_circle_real_mass : fullCircleVolume.real univ=2*π := by
  simp [fullCircleVolume,Measure.real,Real.volume_Ioc,pi_pos.le]

theorem actual_cos_mode_L2 {z : ℝ×ℝ→ℝ} (Z : MemLp z 2 diskMeasure) (q : ℕ) (β : ℝ):
    IntegrableOn (fun t=>(weakPointwiseCosMoment z q β t)^2) (Ioo (0:ℝ) 1) volume := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=fullCircleVolume
  have I:Integrable (fun x=>z x^2) diskMeasure:=Z.integrable_sq
  have I0:Integrable (fun x=>z x^2) (μ.prod ν):=I
  have Z0:AEStronglyMeasurable z (μ.prod ν):=Z.aestronglyMeasurable
  have G:Integrable (fun t=>(2*π)*(∫φ,z (t,φ)^2 ∂ν)) μ:=I0.integral_prod_left.const_mul _
  have W:Integrable (weakPointwiseCosMoment z q β) μ:=actual_global_cos_moment_integrable Z q β
  let c:=fun φ:ℝ=>cos ((q:ℝ)*φ+β)
  have C:Continuous c:=by unfold c;fun_prop
  have CI:Integrable (fun φ=>c φ^2) ν:=by
    apply (integrable_const (1:ℝ)).mono' ((C.pow 2).aestronglyMeasurable)
    exact ae_of_all _ fun φ=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      change cos ((q:ℝ)*φ+β)^2≤1
      nlinarith only [sin_sq_add_cos_sq ((q:ℝ)*φ+β),sq_nonneg (sin ((q:ℝ)*φ+β))]
  have CL:MemLp c 2 ν:=(memLp_two_iff_integrable_sq C.aestronglyMeasurable).mpr CI
  have E:(∫φ,c φ^2 ∂ν)≤2*π:=by
    calc
      _≤∫φ,(1:ℝ) ∂ν:=integral_mono CI (integrable_const _) fun φ=>by
        change cos ((q:ℝ)*φ+β)^2≤1
        nlinarith only [sin_sq_add_cos_sq ((q:ℝ)*φ+β),sq_nonneg (sin ((q:ℝ)*φ+β))]
      _=2*π:=by rw [integral_const,smul_eq_mul,mul_one,show ν.real univ=2*π from full_circle_real_mass]
  apply G.mono' (W.aestronglyMeasurable.pow _)
  filter_upwards [I0.prod_right_ae,Z0.prodMk_left] with t T K
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have X:MemLp (fun φ=>z (t,φ)) 2 ν:=(memLp_two_iff_integrable_sq K).mpr T
  exact (integral_real_cauchy_sq X CL).trans
    (by rw [mul_comm];exact mul_le_mul_of_nonneg_right E (integral_nonneg fun _=>sq_nonneg _))

theorem weighted_radial_cos_moment_eq (u : DiskEnergyHilbert) (q : ℕ) (β t : ℝ)
    (T : t∈Ioo (0:ℝ) 1):
    weakPointwiseCosMoment (u 0) q β t=sqrt (radialWeight t)*weakPointwiseCosMoment (weakUnweightedR u) q β t := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  unfold weakPointwiseCosMoment
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun φ=>by
    unfold weakUnweightedR
    dsimp
    field_simp [(sqrt_pos.mpr P).ne']

theorem weighted_angular_sin_moment_eq (u : DiskEnergyHilbert) (q : ℕ) (β t : ℝ)
    (T : t∈Ioo (0:ℝ) 1):
    weakPointwiseSinMoment (u 1) q β t=sqrt (angularWeight t)*weakPointwiseSinMoment (weakUnweightedA u) q β t := by
  have P:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
  unfold weakPointwiseSinMoment
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun φ=>by
    unfold weakUnweightedA
    dsimp
    field_simp [(sqrt_pos.mpr P).ne']

theorem full_periodic_gradient_weighted_mode_integrable (u : DiskEnergyHilbert) (q : ℕ) (β : ℝ):
    IntegrableOn (fun t=>radialWeight t*(weakPointwiseCosMoment (weakUnweightedR u) q β t)^2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun t=>angularWeight t*(weakPointwiseSinMoment (weakUnweightedA u) q β t)^2) (Ioo (0:ℝ) 1) volume := by
  constructor
  · apply (actual_cos_mode_L2 (Lp.memLp (u 0)) q β).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have P:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
    rw [weighted_radial_cos_moment_eq u q β t T,mul_pow,sq_sqrt P]
  · have X:IntegrableOn (fun t=>(weakPointwiseSinMoment (u 1) q β t)^2) (Ioo (0:ℝ) 1) volume:=by
      rw [actual_global_sin_moment_eq_cos]
      exact actual_cos_mode_L2 (Lp.memLp (u 1)) q (β-π/2)
    apply X.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have P:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
    rw [weighted_angular_sin_moment_eq u q β t T,mul_pow,sq_sqrt P]

#print axioms actual_cos_mode_L2
#print axioms full_periodic_gradient_weighted_mode_integrable
end AdS4CFT3.DiskQES.Angular
