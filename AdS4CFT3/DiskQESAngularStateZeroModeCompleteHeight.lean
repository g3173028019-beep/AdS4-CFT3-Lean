import AdS4CFT3.DiskQESAngularStateForceGlobalMeasuredMode
import AdS4CFT3.DiskQESAngularStateClosedModeHeight

/-!
# Actual regular continuous zero-mode state height
For arbitrary L² state source the genuine measured zero
mode has natural regular finite axis height from its
source tail current and integrable actual derivative.
The physical closed extension carries this value rather
than imposing zero as for positive harmonics. The true
radial Hardy trace bounds its vacuum rim behavior, and
its continuous full-chart boundedness gives a common
O(t sqrt(t)) trace for the actual measured zero mode.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_state_zero_mode_closed_height {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) (F : DiskGradientL2):
    let u:=periodicHeightForce H P F
    let z:=periodicHeightOperator H P u
    ∃v:ℝ→ℝ,Continuous v ∧
      v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment z 0 0 ∧
      ∃C≥0,∀t∈Icc (0:ℝ) 1,|v t|≤C*t*sqrt t := by
  dsimp only
  let u:=periodicHeightForce H P F
  let z:=periodicHeightOperator H P u
  obtain ⟨v,V,R,A,I,L⟩:=actual_state_force_global_measured_mode H P F 0 0
  have F0:=actual_cos_moment_memLp (Lp.memLp F) 0 0
  obtain ⟨axis,L1⟩:=actual_state_zero_mode_axis_height V R F0
  let w:=closedStateModeHeight v axis
  have C:=closed_state_mode_height_continuous (fun t T=>(V.C1 t T).1.continuousAt) L L1
  obtain ⟨WM,WD⟩:=actual_closed_state_mode_height_measured V axis
  obtain ⟨B,BB⟩:=isCompact_Icc.exists_bound_of_continuousOn (C.continuousOn (s:=Icc (0:ℝ) 1))
  have B0:0≤B:=(norm_nonneg _).trans (BB 0 ⟨le_rfl,zero_le_one⟩)
  let E:=∫x in Ioo (0:ℝ) 1,radialWeight x*(deriv v x)^2
  have E0:0≤E:=setIntegral_nonneg measurableSet_Ioo fun x X=>
    mul_nonneg (div_pos (AnnularRT.ang_pos X) (sq_pos_of_pos X.1)).le (sq_nonneg _)
  refine ⟨w,C,WM,max ((2/3)*sqrt E) (4*B),(mul_nonneg (by norm_num) (sqrt_nonneg E)).trans (le_max_left _ _),?_⟩
  intro t T
  by_cases Z:t=0
  · simp [Z,w,closedStateModeHeight]
  have T0:0<t:=lt_of_le_of_ne T.1 (Ne.symm Z)
  by_cases R0:t≤1/2
  · have B0:=actual_state_C1_rim_hardy V L R T0 R0
    have A:|v t|≤(2/3)*sqrt E*t*sqrt t:=by
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg E)) T.1) (sqrt_nonneg t))).mp
      rw [sq_abs]
      simp only [mul_pow,sq_sqrt E0,sq_sqrt T.1]
      nlinarith only [B0]
    change |closedStateModeHeight v axis t|≤_
    rw [closed_state_mode_height_interior ⟨T0,R0.trans_lt (by norm_num)⟩]
    exact A.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ((2/3)*sqrt E) (4*B)) T.1) (sqrt_nonneg t))
  · have X:1/2≤t:=le_of_not_ge R0
    have Y:t≤sqrt t:=by
      apply (sq_le_sq₀ T.1 (sqrt_nonneg _)).mp
      rw [sq_sqrt T.1]
      nlinarith only [mul_le_mul_of_nonneg_left T.2 T.1]
    have Z0:1/4≤t*sqrt t:=by nlinarith only [mul_le_mul X (X.trans Y) (by norm_num : (0:ℝ)≤1/2) T.1]
    have K:=mul_le_mul_of_nonneg_left Z0 (by positivity : 0≤4*B)
    have A:|w t|≤B:=by simpa only [Real.norm_eq_abs] using BB t T
    have NN:=mul_le_mul_of_nonneg_right (le_max_right ((2/3)*sqrt E) (4*B)) (mul_nonneg T.1 (sqrt_nonneg t))
    nlinarith only [A,K,NN]

#print axioms actual_state_zero_mode_closed_height
end AdS4CFT3.DiskQES.Angular
