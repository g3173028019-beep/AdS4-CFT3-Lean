import AdS4CFT3.TwistedABJMActualSplitPairedDerivative
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Positive short-range kernel on the true asymmetric physical strip

No uniform interior angular gap is assumed. For each true natural
angle alpha, the short radial interaction is the integrated positive
occupancy deficit, with a uniform upper bound 8 exp(-|t|) and at
each fixed internal comparison angle a strictly positive local
floor. The natural reciprocal reflection, valid for arbitrary
split chemical angles, replaces equal-angle special symmetry.
-/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set MeasureTheory intervalIntegral
variable {a b α:ℝ}

def actualSplitPhysicalDefect(a b α t:ℝ):ℝ:=1-actualSplitNaturalOccupancy a b α t
def actualSplitPhysicalTail(a b α t:ℝ):ℝ:=∫u in Ioi t,actualSplitPhysicalDefect a b α u
def actualSplitPhysicalKernel(a b α t:ℝ):ℝ:=actualSplitPhysicalTail a b α |t|
def actualSplitPhysicalBulkOffset(a b α:ℝ):ℝ:=
  actualSplitPhysicalTail a b α 0-actualSplitJointPairPotential a b 0 α

theorem actual_split_physical_zero_allowed(P:actualSplitNaturalParameters a b):
    (0:ℝ)∈actualSplitAllowedAngles a b:=⟨by linarith [P.2.2.1],P.1⟩

theorem actual_split_physical_defect_pos(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b)(t:ℝ):
    0<actualSplitPhysicalDefect a b α t:=
  sub_pos.mpr (actual_split_occupancy_phase_occupancy_range a b α P
    ((actual_split_allowed_angle_strip a b 0 α).mpr A) t).2

theorem actual_split_physical_defect_exp(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){t:ℝ}(T:0≤t):
    actualSplitPhysicalDefect a b α t≤8*Real.exp (-t):=by
  unfold actualSplitPhysicalDefect
  linarith [actual_split_occupancy_phase_positive_tail_lower a b α P
    ((actual_split_allowed_angle_strip a b 0 α).mpr A) T]

theorem actual_split_physical_defect_cont(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b):Continuous (actualSplitPhysicalDefect a b α):=
  continuous_const.sub (actual_split_occupancy_phase_occupancy_continuous a b α P
    ((actual_split_allowed_angle_strip a b 0 α).mpr A))

theorem actual_split_physical_defect_integrable(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){t:ℝ}(T:0≤t):
    IntegrableOn (actualSplitPhysicalDefect a b α) (Ioi t):=by
  apply ((integrableOn_exp_neg_Ioi t).const_mul 8).mono' (actual_split_physical_defect_cont P A).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u U
  rw [Real.norm_of_nonneg (actual_split_physical_defect_pos P A u).le]
  exact actual_split_physical_defect_exp P A (T.trans U.le)

theorem actual_split_physical_tail_nonneg(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b)(t:ℝ):0≤actualSplitPhysicalTail a b α t:=
  integral_nonneg fun u=>(actual_split_physical_defect_pos P A u).le

theorem actual_split_physical_tail_exp(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){t:ℝ}(T:0≤t):
    actualSplitPhysicalTail a b α t≤8*Real.exp (-t):=by
  have H:=integral_mono_ae (actual_split_physical_defect_integrable P A T)
    ((integrableOn_exp_neg_Ioi t).const_mul 8)
    (show actualSplitPhysicalDefect a b α≤ᵐ[volume.restrict (Ioi t)] fun u=>8*Real.exp (-u) from by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u U
      exact actual_split_physical_defect_exp P A (T.trans U.le))
  simpa only [actualSplitPhysicalTail,MeasureTheory.integral_const_mul,integral_exp_neg_Ioi] using H

theorem actual_split_physical_tail_difference(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){s t:ℝ}(S:0≤s)(T:s≤t):
    actualSplitPhysicalTail a b α s-actualSplitPhysicalTail a b α t=
      ∫u in s..t,actualSplitPhysicalDefect a b α u:=
  integral_Ioi_sub_Ioi (actual_split_physical_defect_integrable P A S) T

theorem actual_split_physical_tail_antitone(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){s t:ℝ}(S:0≤s)(T:s≤t):
    actualSplitPhysicalTail a b α t≤actualSplitPhysicalTail a b α s:=by
  have H:=intervalIntegral.integral_nonneg (μ:=volume) T (fun u _=>(actual_split_physical_defect_pos P A u).le)
  rw [←actual_split_physical_tail_difference P A S T] at H
  linarith

theorem actual_split_physical_kernel_bounds(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b)(t:ℝ):
    0≤actualSplitPhysicalKernel a b α t∧actualSplitPhysicalKernel a b α t≤8*Real.exp (-|t|):=
  ⟨actual_split_physical_tail_nonneg P A _,actual_split_physical_tail_exp P A (abs_nonneg t)⟩

theorem actual_split_physical_kernel_local_floor(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){t:ℝ}(T:|t|≤1):
    actualSplitPhysicalDefect a b α 2≤actualSplitPhysicalKernel a b α t:=by
  have M:=actual_split_occupancy_phase_occupancy_strict_mono a b α P
    ((actual_split_allowed_angle_strip a b 0 α).mpr A)
  have D(u:ℝ)(U:u∈Icc (1:ℝ) 2):actualSplitPhysicalDefect a b α 2≤actualSplitPhysicalDefect a b α u:=by
    unfold actualSplitPhysicalDefect
    linarith [M.monotone U.2]
  have I:=intervalIntegral.integral_mono_on (by norm_num:(1:ℝ)≤2)
    (continuous_const.intervalIntegrable (μ:=volume) 1 2)
    ((actual_split_physical_defect_cont P A).intervalIntegrable _ _) D
  rw [intervalIntegral.integral_const] at I
  simp only [show (2:ℝ)-1=1 by norm_num,one_smul] at I
  rw [←actual_split_physical_tail_difference P A (by norm_num:(0:ℝ)≤1) (by norm_num:(1:ℝ)≤2)] at I
  exact (I.trans (by linarith [actual_split_physical_tail_nonneg P A 2])).trans
    (actual_split_physical_tail_antitone P A (abs_nonneg t) T)

theorem actual_split_physical_positive_pair_exact(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){t:ℝ}(T:0≤t):
    actualSplitJointPairPotential a b t α-t+actualSplitPhysicalBulkOffset a b α=
      actualSplitPhysicalKernel a b α t:=by
  have E:=actual_split_physical_tail_difference P A le_rfl T
  have V:actualSplitJointPairPotential a b t α-actualSplitJointPairPotential a b 0 α=
      ∫u in (0:ℝ)..t,actualSplitNaturalOccupancy a b α u:=by
    unfold actualSplitJointPairPotential actualSplitNaturalPrimitive
    simp
  unfold actualSplitPhysicalDefect at E
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((actual_split_occupancy_phase_occupancy_continuous a b α P
      ((actual_split_allowed_angle_strip a b 0 α).mpr A)).intervalIntegrable _ _),
    intervalIntegral.integral_const] at E
  simp only [sub_zero,smul_eq_mul,mul_one] at E
  rw [actualSplitPhysicalBulkOffset,actualSplitPhysicalKernel,abs_of_nonneg T]
  linarith

theorem actual_split_physical_pair_exact(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b)(t:ℝ):
    actualSplitJointPairPotential a b t α-max t 0+actualSplitPhysicalBulkOffset a b α=
      actualSplitPhysicalKernel a b α t:=by
  by_cases T:0≤t
  · rw [max_eq_left T];exact actual_split_physical_positive_pair_exact P A T
  · have N:0≤ -t:=neg_nonneg.mpr (le_of_not_ge T)
    have E:=actual_split_physical_positive_pair_exact P A N
    have C:Continuous (actualSplitNaturalOccupancy a b α):=
      actual_split_occupancy_phase_occupancy_continuous a b α P
        ((actual_split_allowed_angle_strip a b 0 α).mpr A)
    have V(s:ℝ):actualSplitJointPairPotential a b s α-actualSplitJointPairPotential a b 0 α=
        ∫u in (0:ℝ)..s,actualSplitNaturalOccupancy a b α u:=by
      unfold actualSplitJointPairPotential actualSplitNaturalPrimitive;simp
    have H:(∫u in (0:ℝ)..(-t),actualSplitNaturalOccupancy a b α (-u))=
        ∫u in (t:ℝ)..0,actualSplitNaturalOccupancy a b α u:=by
      simpa using (intervalIntegral.integral_comp_neg (f:=actualSplitNaturalOccupancy a b α) (a:=0) (b:= -t))
    have S:∀u,actualSplitNaturalOccupancy a b α (-u)=1-actualSplitNaturalOccupancy a b α u:=
      fun u=>(actual_split_natural_matter_radial_symmetry a b P u α A).1
    simp_rw [S] at H
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (C.intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_symm 0 t] at H
    simp only [sub_zero,smul_eq_mul,mul_one] at H
    have K:actualSplitPhysicalKernel a b α (-t)=actualSplitPhysicalKernel a b α t:=by simp [actualSplitPhysicalKernel]
    rw [K] at E
    rw [max_eq_right (le_of_not_ge T),sub_zero]
    linarith [V t,V (-t)]

#print axioms actual_split_physical_kernel_bounds
#print axioms actual_split_physical_kernel_local_floor
#print axioms actual_split_physical_pair_exact
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
