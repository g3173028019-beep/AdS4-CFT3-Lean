import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalDarbouxPartnerCore
import AdS4CFT3.HydroElectricRNFiniteKAnalyticMaster
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
# Uniform zero-frequency kernel after the extremal optical Darboux transform

The compact optical depth difference is bounded by 1/y−1/x.
The partner potential load is O(y), so their product is
uniformly bounded even at s=0. The entire-in-frequency
integrated exponential kernel is used, rather than a singular
formula divided by s. This supplies the needed uniform
closed-causal bound including the extremal throat and zero.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

lemma optical_p_lower {x:ℝ} (X:x∈Ioc 0 1):x^2≤p 3 x:=by
  unfold p
  rw [ext_f_exact]
  have Q:0≤1-x:=sub_nonneg.mpr X.2
  have A:1≤1+2*(1-x)+3*(1-x)^2:=by nlinarith [sq_nonneg (1-x)]
  have T:=mul_le_mul_of_nonneg_left A (sq_nonneg x)
  convert T using 1 <;>ring

lemma reverse_depth_derivative {x:ℝ} (X:x∈Ioc 0 1):
    HasDerivAt (fun t=>depth 3 (1-t)) (-1/p 3 x) x:=by
  have D:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by
    simpa only [id_eq,zero_sub] using (hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id x)
  apply ((ext_depthD (reverse_chart X)).comp x D).congr_deriv
  unfold p
  ring

lemma optical_depth_sub_inverse_mono:
    MonotoneOn (fun x:ℝ=>depth 3 (1-x)-1/x) (Ioc 0 1):=by
  have D:∀x∈Ioc (0:ℝ) 1,HasDerivAt (fun x:ℝ=>depth 3 (1-x)-1/x)
      (-1/p 3 x+1/x^2) x:=by
    intro x X
    have I:HasDerivAt (fun y:ℝ=>1/y) (-1/x^2) x:=by
      apply ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id x) X.1.ne').congr_deriv
      simp
    apply ((reverse_depth_derivative X).fun_sub I).congr_deriv
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
  · intro x X;exact (D x X).continuousAt.continuousWithinAt
  · intro x X;exact (D x (interior_subset X)).differentiableAt.differentiableWithinAt
  · intro x X
    have T:=interior_subset X
    rw [(D x T).deriv]
    have E:=one_div_le_one_div_of_le (sq_pos_of_pos T.1) (optical_p_lower T)
    rw [neg_div]
    linarith

lemma optical_depth_gap_bound {x y:ℝ} (Y:y∈Ioc 0 1) (X:x∈Ioc 0 1) (yx:y≤x):
    0≤depth 3 (1-y)-depth 3 (1-x) ∧ depth 3 (1-y)-depth 3 (1-x)≤ 1/y-1/x:=by
  exact ⟨sub_nonneg.mpr (ext_depth_reverse_anti Y X yx),by linarith [optical_depth_sub_inverse_mono Y X yx]⟩

def opticalGap (x y:ℝ):ℝ:=depth 3 (1-y)-depth 3 (1-max x y)
lemma optical_gap_bound {x y:ℝ} (X:x∈Icc 0 1) (Y:y∈Ioc 0 1):
    0≤opticalGap x y ∧ opticalGap x y≤1/y:=by
  have T:max x y∈Ioc (0:ℝ) 1:=⟨Y.1.trans_le (le_max_right _ _),max_le X.2 Y.2⟩
  obtain ⟨A,B⟩:=optical_depth_gap_bound Y T (le_max_right _ _)
  exact ⟨A,B.trans (sub_le_self _ (one_div_nonneg.mpr T.1.le))⟩
lemma optical_gap_zero_of_le {x y:ℝ} (H:x≤y):opticalGap x y=0:=by
  simp [opticalGap,max_eq_right H]

def thresholdKernel (s:ℂ) (d:ℝ):ℂ:=∫ t in (0:ℝ)..d,Complex.exp (-2*s*(t:ℂ))

lemma threshold_exp_cap {s:ℂ} (S:s∈closedRight) {t:ℝ} (T:0≤t):
    ‖Complex.exp (-2*s*(t:ℂ))‖≤1:=by
  rw [Complex.norm_exp]
  have Z:(-2*s*(t:ℂ)).re= -2*s.re*t:=by simp [Complex.mul_re,Complex.mul_im]
  rw [Z]
  exact (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) S) T)).trans_eq Real.exp_zero

lemma threshold_kernel_bound {s:ℂ} (S:s∈closedRight) {d:ℝ} (D:0≤d):
    ‖thresholdKernel s d‖≤d:=by
  unfold thresholdKernel
  have H:=intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=fun t:ℝ=>Complex.exp (-2*s*(t:ℂ)))
    D (ae_of_all _ (fun t T=>threshold_exp_cap S T.1.le)) (by exact intervalIntegrable_const (c:=1))
  simpa using H

@[simp] lemma threshold_kernel_zero_depth (s:ℂ):thresholdKernel s 0=0:=by simp [thresholdKernel]
@[simp] lemma threshold_kernel_zero_frequency (d:ℝ):thresholdKernel 0 d=(d:ℂ):=by simp [thresholdKernel]

lemma threshold_kernel_nonzero_frequency {s:ℂ} (s0:s≠0) (d:ℝ):
    thresholdKernel s d=(1-Complex.exp (-2*s*(d:ℂ)))/(2*s):=by
  unfold thresholdKernel
  rw [integral_exp_mul_complex (mul_ne_zero (by norm_num) s0)]
  simp only [ofReal_zero,mul_zero,Complex.exp_zero]
  ring

lemma threshold_kernel_depth_continuous (s:ℂ):Continuous (thresholdKernel s):=by
  unfold thresholdKernel
  apply intervalIntegral.continuous_primitive
  intro a b
  apply Continuous.intervalIntegrable
  fun_prop

lemma threshold_kernel_hol {d:ℝ} (D:0≤d):
    DifferentiableOn ℂ (fun s=>thresholdKernel s d) openRight:=by
  apply Jost.holomorphic_interval D openRight_open (M:=1)
  · intro s S
    apply Continuous.measurable
    fun_prop
  · intro t T
    apply Differentiable.differentiableOn
    fun_prop
  · intro s S t T;exact threshold_exp_cap (open_closed S) T.1.le

lemma threshold_kernel_closed {d:ℝ} (D:0≤d):
    ContinuousOn (fun s=>thresholdKernel s d) closedRight:=by
  intro v V
  unfold thresholdKernel
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>1)
  · filter_upwards [self_mem_nhdsWithin] with s _
    exact (show Continuous (fun t:ℝ=>Complex.exp (-2*s*(t:ℂ))) by fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s S
    apply ae_of_all
    intro t T
    rw [uIoc_of_le D] at T
    exact threshold_exp_cap S T.1.le
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro t T
    have C:Continuous (fun s:ℂ=>Complex.exp (-2*s*(t:ℂ))):=by fun_prop
    exact C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

def opticalThresholdKernel (s:ℂ) (x y:ℝ):ℂ:=
  if y∈Ioc 0 1 then thresholdKernel s (opticalGap x y)*opticalPartnerLoad y else 0

lemma optical_threshold_uniform_bound {s:ℂ} (S:s∈closedRight) {x:ℝ} (X:x∈Icc 0 1) (y:ℝ):
    ‖opticalThresholdKernel s x y‖≤8:=by
  unfold opticalThresholdKernel
  split_ifs with Y
  · obtain ⟨A,B⟩:=optical_gap_bound X Y
    rw [norm_mul]
    calc
      _≤(1/y)*(8*y):=mul_le_mul ((threshold_kernel_bound S A).trans B)
        (optical_partner_weight_bound ⟨Y.1.le,Y.2⟩) (norm_nonneg _) (one_div_nonneg.mpr Y.1.le)
      _=8:=by field_simp [Y.1.ne']
  · simp

lemma optical_threshold_zero_upstream (s:ℂ) {x y:ℝ} (xy:x≤y):
    opticalThresholdKernel s x y=0:=by
  simp [opticalThresholdKernel,optical_gap_zero_of_le xy]

lemma optical_threshold_hol (x y:ℝ) (X:x∈Icc 0 1):
    DifferentiableOn ℂ (fun s=>opticalThresholdKernel s x y) openRight:=by
  by_cases Y:y∈Ioc (0:ℝ) 1
  · simpa only [opticalThresholdKernel,if_pos Y] using
      (threshold_kernel_hol (optical_gap_bound X Y).1).mul_const (opticalPartnerLoad y)
  · simpa only [opticalThresholdKernel,if_neg Y] using
      (differentiableOn_const (0:ℂ):DifferentiableOn ℂ (fun _ :ℂ=>(0:ℂ)) openRight)

lemma optical_threshold_closed (x y:ℝ) (X:x∈Icc 0 1):
    ContinuousOn (fun s=>opticalThresholdKernel s x y) closedRight:=by
  by_cases Y:y∈Ioc (0:ℝ) 1
  · simpa only [opticalThresholdKernel,if_pos Y] using
      (threshold_kernel_closed (optical_gap_bound X Y).1).mul_const (opticalPartnerLoad y)
  · simpa only [opticalThresholdKernel,if_neg Y] using (continuousOn_const:ContinuousOn (fun _ :ℂ=>(0:ℂ)) closedRight)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
