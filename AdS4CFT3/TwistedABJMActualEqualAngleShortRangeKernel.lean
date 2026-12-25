import AdS4CFT3.TwistedABJMActualEqualAnglePairMatter
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Exact short-range radial interaction in the real equal-angle ABJM saddle

Subtract the actual long-range step from the unwrapped matter
phase primitive. The remaining additive constant is fixed by
the integrable positive occupation defect on the positive
half-ray. The genuine pair potential at its central angular
point is exactly max(t,0) minus that single constant and plus
a positive short-range radial kernel. We use the previous
original four-chiral phase tail, with no assumed continuum
density or separation of the physical roots. -/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set MeasureTheory intervalIntegral

def actualEqualCentralPhaseDefect(t:ℝ):ℝ:=
  1-actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles 0 t

def actualEqualCentralTail(a:ℝ):ℝ:=
  ∫u in Ioi a,actualEqualCentralPhaseDefect u

def actualEqualCentralShortKernel(t:ℝ):ℝ:=actualEqualCentralTail |t|

def actualEqualCentralBulkConstant:ℝ:=actualEqualCentralTail 0

theorem actual_equal_zero_allowed:(0:ℝ)∈actualPrincipalAllowedAngles actualEqualPrincipalAngles:=by
  rw [actual_equal_principal_allowed]
  exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem actual_equal_central_defect_positive(t:ℝ):0<actualEqualCentralPhaseDefect t:=
  sub_pos.mpr (actual_fixed_angle_phase_occupancy_range actualEqualPrincipalAngles 0
    actual_equal_principal_angles_balanced ((actual_allowed_angle_strip _ 0 0).mpr actual_equal_zero_allowed) t).2

theorem actual_equal_central_defect_tail{t:ℝ}(T:0≤t):
    actualEqualCentralPhaseDefect t≤2*Real.exp (-t):=by
  unfold actualEqualCentralPhaseDefect
  linarith [actual_fixed_angle_phase_positive_tail_lower actualEqualPrincipalAngles 0
    actual_equal_principal_angles_balanced ((actual_allowed_angle_strip _ 0 0).mpr actual_equal_zero_allowed) T]

theorem actual_equal_central_defect_continuous:Continuous actualEqualCentralPhaseDefect:=
  continuous_const.sub (actual_fixed_angle_phase_occupancy_continuous _ _
    ((actual_allowed_angle_strip _ 0 0).mpr actual_equal_zero_allowed))

theorem actual_equal_central_defect_integrable{a:ℝ}(A:0≤a):
    IntegrableOn actualEqualCentralPhaseDefect (Ioi a):=by
  apply ((integrableOn_exp_neg_Ioi a).const_mul 2).mono' actual_equal_central_defect_continuous.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (actual_equal_central_defect_positive t).le]
  exact actual_equal_central_defect_tail (A.trans ht.le)

theorem actual_equal_central_tail_nonnegative(a:ℝ):
    0≤actualEqualCentralTail a:=by
  unfold actualEqualCentralTail
  exact integral_nonneg fun t=>(actual_equal_central_defect_positive t).le

theorem actual_equal_central_tail_bound{a:ℝ}(A:0≤a):actualEqualCentralTail a≤2*Real.exp (-a):=by
  have H:=integral_mono_ae (actual_equal_central_defect_integrable A)
    ((integrableOn_exp_neg_Ioi a).const_mul 2)
    (show actualEqualCentralPhaseDefect≤ᵐ[volume.restrict (Ioi a)] fun t=>2*Real.exp (-t) from by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      exact actual_equal_central_defect_tail (A.trans ht.le))
  simpa only [actualEqualCentralTail,MeasureTheory.integral_const_mul,integral_exp_neg_Ioi] using H

theorem actual_equal_central_tail_difference{a b:ℝ}(A:0≤a)(H:a≤b):
    actualEqualCentralTail a-actualEqualCentralTail b=
      ∫t in a..b,actualEqualCentralPhaseDefect t:=
  integral_Ioi_sub_Ioi (actual_equal_central_defect_integrable A) H

theorem actual_equal_central_tail_antitone{a b:ℝ}(A:0≤a)(H:a≤b):
    actualEqualCentralTail b≤actualEqualCentralTail a:=by
  have I:0≤∫t in a..b,actualEqualCentralPhaseDefect t:=
    intervalIntegral.integral_nonneg H (fun t _=>(actual_equal_central_defect_positive t).le)
  rw [←actual_equal_central_tail_difference A H] at I
  linarith

theorem actual_equal_central_kernel_bounds(t:ℝ):
    0≤actualEqualCentralShortKernel t ∧ actualEqualCentralShortKernel t≤2*Real.exp (-|t|):=
  ⟨actual_equal_central_tail_nonnegative _,actual_equal_central_tail_bound (abs_nonneg t)⟩

theorem actual_equal_central_local_kernel_floor(t:ℝ)(T:|t|≤1):
    actualEqualCentralPhaseDefect 2≤actualEqualCentralShortKernel t:=by
  have D(t:ℝ)(ht:t∈Icc (1:ℝ) 2):actualEqualCentralPhaseDefect 2≤actualEqualCentralPhaseDefect t:=by
    unfold actualEqualCentralPhaseDefect
    have H:=actual_fixed_angle_phase_occupancy_strict_mono actualEqualPrincipalAngles 0
      ((actual_allowed_angle_strip _ 0 0).mpr actual_equal_zero_allowed)
    linarith [H.monotone ht.2]
  have I:=intervalIntegral.integral_mono_on (by norm_num:(1:ℝ)≤2)
    (continuous_const.intervalIntegrable (μ:=volume) 1 2)
    (actual_equal_central_defect_continuous.intervalIntegrable _ _) D
  rw [intervalIntegral.integral_const] at I
  simp only [sub_self,show (2:ℝ)-1=1 by norm_num,one_smul] at I
  have H:=actual_equal_central_tail_difference (by norm_num:(0:ℝ)≤1) (by norm_num:(1:ℝ)≤2)
  rw [←H] at I
  exact (I.trans (by linarith [actual_equal_central_tail_nonnegative 2])).trans
    (actual_equal_central_tail_antitone (abs_nonneg t) T)

theorem actual_equal_central_positive_pair_exact{t:ℝ}(T:0≤t):
    actualPrincipalJointPairPotential actualEqualPrincipalAngles t 0-
      t+actualEqualCentralBulkConstant=actualEqualCentralShortKernel t:=by
  have E:=actual_equal_central_tail_difference (a:=0) (b:=t) le_rfl T
  have V:actualPrincipalJointPairPotential actualEqualPrincipalAngles t 0=
      ∫u in (0:ℝ)..t,actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles 0 u:=by
    simp [actualPrincipalJointPairPotential,actualFixedAngleRadialPrimitive]
  unfold actualEqualCentralPhaseDefect at E
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((actual_fixed_angle_phase_occupancy_continuous _ _
      ((actual_allowed_angle_strip _ 0 0).mpr actual_equal_zero_allowed)).intervalIntegrable _ _),
    intervalIntegral.integral_const] at E
  simp only [sub_zero,smul_eq_mul,mul_one] at E
  rw [V,actualEqualCentralBulkConstant,actualEqualCentralShortKernel,abs_of_nonneg T]
  linarith

theorem actual_equal_central_pair_exact(t:ℝ):
    actualPrincipalJointPairPotential actualEqualPrincipalAngles t 0-
      max t 0+actualEqualCentralBulkConstant=actualEqualCentralShortKernel t:=by
  by_cases T:0≤t
  · rw [max_eq_left T];exact actual_equal_central_positive_pair_exact T
  · have N:0≤-t:=neg_nonneg.mpr (le_of_not_ge T)
    have E:=actual_equal_central_positive_pair_exact N
    have V(t:ℝ):actualPrincipalJointPairPotential actualEqualPrincipalAngles t 0=
      ∫u in (0:ℝ)..t,actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles 0 u:=by
      simp [actualPrincipalJointPairPotential,actualFixedAngleRadialPrimitive]
    have C:Continuous (actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles 0):=
      actual_fixed_angle_phase_occupancy_continuous _ _ ((actual_allowed_angle_strip _ 0 0).mpr actual_equal_zero_allowed)
    have H:(∫u in (0:ℝ)..(-t),actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles 0 (-u))=
        ∫u in (t:ℝ)..0,actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles 0 u:=by
      simpa using (intervalIntegral.integral_comp_neg (f:=actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles 0) (a:=0) (b:= -t))
    have S:∀u,actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles 0 (-u)=
        1-actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles 0 u:=fun u=>
      (actual_equal_angle_matter_radial_symmetry u 0 actual_equal_zero_allowed).1
    simp_rw [S] at H
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (C.intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_symm 0 t] at H
    simp only [sub_zero,smul_eq_mul,mul_one] at H
    rw [V] at E ⊢
    rw [max_eq_right (le_of_not_ge T),sub_zero]
    have K:actualEqualCentralShortKernel (-t)=actualEqualCentralShortKernel t:=by simp [actualEqualCentralShortKernel]
    rw [K] at E
    linarith

#print axioms actual_equal_central_kernel_bounds
#print axioms actual_equal_central_local_kernel_floor
#print axioms actual_equal_central_pair_exact
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
