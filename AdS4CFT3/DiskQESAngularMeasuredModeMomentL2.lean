import AdS4CFT3.DiskQESAngularWeakFourierWeightedBounds
import AdS4CFT3.DiskQESAngularWeakEnergyAreaContinuity

/-!
# Actual measured Fourier moment is a bounded L² operator
The physical full-circle real cosine moment has genuine
L² radial norm bounded by sqrt(2π) times the physical
product L² norm. The operator is linear on actual measured
classes, by Fubini and genuine integrability of each
almost-everywhere angular slice. This supplies the precise
convergence mechanism to transfer UV estimates from
actual physical graph approximants to weak radial modes.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

abbrev PhysicalRadialL2:=Lp ℝ 2 (volume.restrict (Ioo (0:ℝ) 1))

local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem actual_cos_mode_l2_point_bound {z : ℝ×ℝ→ℝ} (Z : MemLp z 2 diskMeasure) (q : ℕ) (β : ℝ):
    ∀ᵐt ∂volume.restrict (Ioo (0:ℝ) 1),(weakPointwiseCosMoment z q β t)^2≤2*π*(∫φ,z (t,φ)^2 ∂fullCircleVolume) := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=fullCircleVolume
  have I0:Integrable (fun x=>z x^2) (μ.prod ν):=Z.integrable_sq
  have Z0:AEStronglyMeasurable z (μ.prod ν):=Z.aestronglyMeasurable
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
  filter_upwards [I0.prod_right_ae,Z0.prodMk_left] with t T K
  have X:MemLp (fun φ=>z (t,φ)) 2 ν:=(memLp_two_iff_integrable_sq K).mpr T
  exact (integral_real_cauchy_sq X CL).trans
    (by rw [mul_comm];exact mul_le_mul_of_nonneg_right E (integral_nonneg fun _=>sq_nonneg _))

theorem actual_cos_moment_memLp {z : ℝ×ℝ→ℝ} (Z : MemLp z 2 diskMeasure) (q : ℕ) (β : ℝ):
    MemLp (weakPointwiseCosMoment z q β) 2 (volume.restrict (Ioo (0:ℝ) 1)):=
  (memLp_two_iff_integrable_sq (actual_global_cos_moment_integrable Z q β).aestronglyMeasurable).mpr
    (actual_cos_mode_L2 Z q β)

theorem actual_cos_moment_squared_bound {z : ℝ×ℝ→ℝ} (Z : MemLp z 2 diskMeasure) (q : ℕ) (β : ℝ):
    (∫t in Ioo (0:ℝ) 1,(weakPointwiseCosMoment z q β t)^2)≤2*π*(∫x,z x^2 ∂diskMeasure) := by
  have I:Integrable (fun x=>z x^2) ((volume.restrict (Ioo (0:ℝ) 1)).prod fullCircleVolume):=Z.integrable_sq
  have B:=integral_mono_ae (actual_cos_mode_L2 Z q β) (I.integral_prod_left.const_mul (2*π))
    (actual_cos_mode_l2_point_bound Z q β)
  rw [integral_const_mul,←integral_prod _ I] at B
  exact B

def actualMeasuredModeL2 (q : ℕ) (β : ℝ) (z : DiskGradientL2) : PhysicalRadialL2 :=
  (actual_cos_moment_memLp (Lp.memLp z) q β).toLp (weakPointwiseCosMoment z q β)

theorem actual_measured_mode_norm_sq_bound (q : ℕ) (β : ℝ) (z : DiskGradientL2):
    ‖actualMeasuredModeL2 q β z‖^2≤(2*π)*‖z‖^2 := by
  unfold actualMeasuredModeL2
  rw [←real_inner_self_eq_norm_sq,actual_L2_inner_real_measure,disk_L2_norm_sq_integral]
  simpa only [←pow_two] using actual_cos_moment_squared_bound (Lp.memLp z) q β

theorem actual_cos_moment_ae_congr {z w : ℝ×ℝ→ℝ} (E : z=ᵐ[diskMeasure] w) (q : ℕ) (β : ℝ):
    weakPointwiseCosMoment z q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment w q β := by
  have K:(∀ᵐt ∂volume.restrict (Ioo (0:ℝ) 1),∀ᵐφ ∂fullCircleVolume,z (t,φ)=w (t,φ)):=
    Measure.ae_ae_of_ae_prod E
  filter_upwards [K] with t T
  unfold weakPointwiseCosMoment
  apply integral_congr_ae
  filter_upwards [T] with φ X
  rw [X]

theorem actual_measured_mode_sub (q : ℕ) (β : ℝ) (z w : DiskGradientL2):
    actualMeasuredModeL2 q β (z-w)=actualMeasuredModeL2 q β z-actualMeasuredModeL2 q β w := by
  apply Lp.ext
  have E:=actual_cos_moment_ae_congr (Lp.coeFn_sub z w) q β
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=fullCircleVolume
  have CC:Continuous (fun x:ℝ×ℝ=>cos ((q:ℝ)*x.2+β)):=by fun_prop
  have I:Integrable (fun x:ℝ×ℝ=>z x*cos ((q:ℝ)*x.2+β)) diskMeasure:=by
    have K:=Lp.memLp z
    apply (K.integrable (by norm_num)).norm.mono'
    · exact K.aestronglyMeasurable.mul CC.aestronglyMeasurable
    · exact ae_of_all _ fun x=>by
        rw [norm_mul,Real.norm_eq_abs (cos _)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (norm_nonneg (z x))
  have J:Integrable (fun x:ℝ×ℝ=>w x*cos ((q:ℝ)*x.2+β)) diskMeasure:=by
    have K:=Lp.memLp w
    apply (K.integrable (by norm_num)).norm.mono'
    · exact K.aestronglyMeasurable.mul CC.aestronglyMeasurable
    · exact ae_of_all _ fun x=>by
        rw [norm_mul,Real.norm_eq_abs (cos _)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (norm_nonneg (w x))
  have I0:Integrable (fun x:ℝ×ℝ=>z x*cos ((q:ℝ)*x.2+β)) (μ.prod ν):=I
  have J0:Integrable (fun x:ℝ×ℝ=>w x*cos ((q:ℝ)*x.2+β)) (μ.prod ν):=J
  filter_upwards [(actual_cos_moment_memLp (Lp.memLp (z-w)) q β).coeFn_toLp,
    (actual_cos_moment_memLp (Lp.memLp z) q β).coeFn_toLp,
    (actual_cos_moment_memLp (Lp.memLp w) q β).coeFn_toLp,
    Lp.coeFn_sub (actualMeasuredModeL2 q β z) (actualMeasuredModeL2 q β w),E,I0.prod_right_ae,J0.prod_right_ae] with t A B C D E0 I1 J1
  unfold actualMeasuredModeL2 at D ⊢
  rw [A,D,Pi.sub_apply,B,C,E0]
  unfold weakPointwiseCosMoment
  simp_rw [Pi.sub_apply,sub_mul]
  exact integral_sub I1 J1

theorem actual_measured_mode_lipschitz (q : ℕ) (β : ℝ) (z w : DiskGradientL2):
    ‖actualMeasuredModeL2 q β z-actualMeasuredModeL2 q β w‖≤sqrt (2*π)*‖z-w‖ := by
  rw [←actual_measured_mode_sub]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,sq_sqrt (by positivity)]
  exact actual_measured_mode_norm_sq_bound q β (z-w)

#print axioms actual_measured_mode_lipschitz
end AdS4CFT3.DiskQES.Angular
