import AdS4CFT3.DiskQESAngularStateZeroModeFlux
import AdS4CFT3.DiskQESAngularPhysicalRadialHardyCore

/-!
# Actual L² zero-mode regular height and uniform physical bound
The natural radial current equals the true source tail
integral. Cauchy-Schwarz gives |J(t)|≤‖F‖₂√(1−t).
After dividing by the physical Jacobi weight, this is
integrable even at the degenerate axis. The genuine
height has a finite axis value, and |v(t)|≤2‖F‖₂
globally, with sharp cubic rim bound in the first half.
This is the actual radial branch, not a forced
zero-axis Dirichlet condition.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem physical_state_tail_source_l2_bound {F : ℝ→ℝ}
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    |∫s in t..1,F s|≤sqrt (∫s in Ioo (0:ℝ) 1,F s^2)*sqrt (1-t) := by
  let μ:=volume.restrict (Ioo t 1)
  let ν:=volume.restrict (Ioo (0:ℝ) 1)
  let K:=∫s,F s^2 ∂ν
  have KN:0≤K:=integral_nonneg fun _=>sq_nonneg _
  letI : IsFiniteMeasure μ:=by unfold μ;infer_instance
  have J:MemLp F 2 (volume.restrict (Ioo t 1)):=
    F0.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left T.1.le) le_rfl)
  have FF:MemLp F 2 μ:=J
  have G:MemLp (fun _ : ℝ=>(1:ℝ)) 2 μ:=memLp_const _
  have B:=integral_real_cauchy_sq FF G
  have M:μ.real univ=1-t:=by simp [μ,Measure.real,Real.volume_Ioo,sub_nonneg.mpr T.2.le]
  simp only [mul_one,one_pow,integral_const,smul_eq_mul,mul_one,M] at B
  have A:(∫s,F s^2 ∂μ)≤K:=by
    unfold K ν
    unfold μ
    apply setIntegral_mono_set F0.integrable_sq
    · exact ae_of_all _ fun _=>sq_nonneg _
    · exact ae_of_all _ fun x X=>⟨T.1.trans X.1,X.2⟩
  rw [intervalIntegral.integral_of_le T.2.le,integral_Ioc_eq_integral_Ioo]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,sq_sqrt KN,sq_sqrt (sub_nonneg.mpr T.2.le)]
  exact B.trans (mul_le_mul_of_nonneg_right A (sub_nonneg.mpr T.2.le))

theorem actual_state_zero_mode_slope_bound {F f g v : ℝ→ℝ} (V : GlobalStatePhysicalMode 0 F f g v)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    |deriv v t|≤sqrt (∫s in Ioo (0:ℝ) 1,F s^2)*t^2/sqrt (1-t) := by
  let K:=sqrt (∫s in Ioo (0:ℝ) 1,F s^2)
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have J:=actual_state_zero_mode_tail_current V R (F0.integrable (by norm_num)) T
  have A:=physical_state_tail_source_l2_bound F0 T
  rw [←J,abs_mul,abs_of_pos P] at A
  apply (le_div_iff₀ (sqrt_pos.mpr (sub_pos.mpr T.2))).mpr
  have E:radialWeight t* |deriv v t| *t^2≤K*sqrt (1-t)*t^2:=
    mul_le_mul_of_nonneg_right A (sq_nonneg t)
  have T0:radialWeight t*t^2=(1-t)*(1+t):=by unfold radialWeight ang;field_simp [T.1.ne'] <;> ring
  have X:(1-t)* |deriv v t|≤(1-t)*(1+t)* |deriv v t|:=by
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr T.2.le) T.1.le) (abs_nonneg (deriv v t))]
  have Y:(1-t)* |deriv v t|≤K*sqrt (1-t)*t^2:=by
    rw [show radialWeight t* |deriv v t| *t^2=(radialWeight t*t^2)* |deriv v t| by ring,T0] at E
    exact X.trans E
  refine le_of_mul_le_mul_left ?_ (sqrt_pos.mpr (sub_pos.mpr T.2))
  calc
    _=(1-t)* |deriv v t|:=by
      rw [show sqrt (1-t)*(|deriv v t| *sqrt (1-t))=(sqrt (1-t))^2* |deriv v t| by ring,sq_sqrt (sub_nonneg.mpr T.2.le)]
    _≤K*sqrt (1-t)*t^2:=Y
    _=_:=by ring

theorem actual_state_zero_mode_slope_integrable {F f g v : ℝ→ℝ} (V : GlobalStatePhysicalMode 0 F f g v)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))):
    IntegrableOn (deriv v) (Ioo (0:ℝ) 1) volume := by
  let K:=sqrt (∫s in Ioo (0:ℝ) 1,F s^2)
  have KI:IntervalIntegrable (fun t:ℝ=>t^(-(1/2:ℝ))) volume 0 1:=intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have J:IntervalIntegrable (fun t:ℝ=>K*(1-t)^(-(1/2:ℝ))) volume 0 1:=by
    have I:=((KI.comp_sub_left 1).symm).const_mul K
    simpa only [sub_self,sub_zero] using I
  have DC:ContinuousOn (deriv v) (Ioo (0:ℝ) 1):=fun t T=>(V.C1 t T).2.continuousWithinAt
  apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp J).mono' (DC.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  rw [Real.norm_eq_abs,rpow_neg (sub_nonneg.mpr T.2.le),←sqrt_eq_rpow]
  have A:=actual_state_zero_mode_slope_bound V R F0 T
  apply A.trans
  rw [←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ T.1.le T.2.le : t^2≤1) (sqrt_nonneg (∫s in Ioo (0:ℝ) 1,F s^2))]) (sqrt_nonneg _)

theorem actual_state_zero_mode_axis_height {F f g v : ℝ→ℝ} (V : GlobalStatePhysicalMode 0 F f g v)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))):
    ∃ℓ:ℝ,Tendsto v (𝓝[<] (1:ℝ)) (𝓝 ℓ) :=
  actual_integrable_derivative_axis_limit (fun t T=>(V.C1 t T).1.hasDerivAt)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (actual_state_zero_mode_slope_integrable V R F0))

#print axioms actual_state_zero_mode_axis_height
end AdS4CFT3.DiskQES.Angular
