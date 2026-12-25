import AdS4CFT3.TwistedABJMActualSplitInteriorSlopeLower
import AdS4CFT3.TwistedABJMActualSplitPhysicalHistogram
/-!
# Genuine split saddle aggregate exponential energy budget

Integrate the strict fixed-angle slope floor over one physical
radial unit, then integrate the resulting positive defect over
one more unit. The actual comparison short kernel dominates
c exp(-|t|), with c>0 at the prescribed interior mean. The genuine
finite-rank comparison energy cap therefore controls the full
original radial double sum by O(N sqrt N), with no fixed spacing.
-/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset MeasureTheory intervalIntegral
variable {a b α:ℝ}

theorem actual_split_interior_defect_exp_floor(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){t:ℝ}(T:0≤t):
    actualSplitInteriorSlopeFloor b α*Real.exp (-(t+1))≤actualSplitPhysicalDefect a b α t:=by
  let w:=actualSplitPhysicalSlopeWeight a b α
  let g:=actualSplitPhysicalDefect a b α
  let c:=actualSplitInteriorSlopeFloor b α
  have C:=actual_split_physical_slope_weight_cont P A
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _=>actual_split_physical_defect_deriv P A u)
    (C.neg.intervalIntegrable t (t+1))
  change (∫u in t..(t+1),-w u)=g (t+1)-g t at H
  rw [intervalIntegral.integral_neg] at H
  have E:(∫u in t..(t+1),c*Real.exp (-(t+1)))≤∫u in t..(t+1),w u:=by
    apply intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (C.intervalIntegrable _ _)
    intro u U
    have Q:=actual_split_interior_slope_exp_floor P A (T.trans U.1)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [U.2]))
      (actual_split_interior_slope_floor_pos P A).le).trans Q
  rw [intervalIntegral.integral_const] at E
  simp only [show t+1-t=1 by ring,one_smul] at E
  change c*Real.exp (-(t+1))≤g t
  linarith [actual_split_physical_defect_pos P A (t+1)]

def actualSplitInteriorKernelFloor(b α:ℝ):ℝ:=
  actualSplitInteriorSlopeFloor b α*Real.exp (-2)

theorem actual_split_interior_kernel_floor_pos(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b):0<actualSplitInteriorKernelFloor b α:=
  mul_pos (actual_split_interior_slope_floor_pos P A) (Real.exp_pos _)

theorem actual_split_interior_kernel_exp_floor(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b)(t:ℝ):
    actualSplitInteriorKernelFloor b α*Real.exp (-|t|)≤actualSplitPhysicalKernel a b α t:=by
  let r:=|t|
  let g:=actualSplitPhysicalDefect a b α
  let c:=actualSplitInteriorSlopeFloor b α
  have r0:0≤r:=abs_nonneg _
  have C:=actual_split_physical_defect_cont P A
  have E:(∫u in r..(r+1),c*Real.exp (-(r+2)))≤∫u in r..(r+1),g u:=by
    apply intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (C.intervalIntegrable _ _)
    intro u U
    have Q:=actual_split_interior_defect_exp_floor P A (r0.trans U.1)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [U.2]))
      (actual_split_interior_slope_floor_pos P A).le).trans Q
  rw [intervalIntegral.integral_const] at E
  simp only [show r+1-r=1 by ring,one_smul] at E
  rw [←actual_split_physical_tail_difference P A r0 (by linarith :r≤r+1)] at E
  have Z:=actual_split_physical_tail_nonneg P A (r+1)
  change c*Real.exp (-2)*Real.exp (-r)≤actualSplitPhysicalTail a b α r
  rw [mul_assoc,←Real.exp_add,show -2+ -r= -(r+2) by ring]
  linarith

variable {N k:ℕ} {A B d:ℝ}
theorem actual_split_physical_aggregate_exponential(hN:0<N)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)
    (S:ActualSplitControlledSaddle N k A B d)(shift:ℝ):
    let x:=actualSplitCommonShift S.x shift
    (∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|))≤
      (actualSplitPhysicalCap k/actualSplitInteriorKernelFloor B (-d))*(N:ℝ)*Real.sqrt (N:ℝ):=by
  dsimp only
  let x:=actualSplitCommonShift S.x shift
  let c:=actualSplitInteriorKernelFloor B (-d)
  have c0:0<c:=actual_split_interior_kernel_floor_pos P D
  have H:c*(∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|))≤actualSplitPhysicalCenterPair A B d x:=by
    unfold actualSplitPhysicalCenterPair
    simp_rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact actual_split_interior_kernel_exp_floor P D (x j-x i)
  change c*(∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|))≤actualSplitPhysicalCenterPair A B d (actualSplitCommonShift S.x shift) at H
  rw [actual_split_physical_center_pair_shift] at H
  have E:=H.trans (actual_split_physical_center_pair_cap hN P D S)
  change (∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|))≤_
  rw [show actualSplitPhysicalCap k/actualSplitInteriorKernelFloor B (-d)*(N:ℝ)*Real.sqrt (N:ℝ)=
    (actualSplitPhysicalCap k*(N:ℝ)*Real.sqrt (N:ℝ))/c by dsimp [c];ring,
    le_div_iff₀ c0,mul_comm]
  exact E

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
