import AdS4CFT3.TwistedABJMActualEqualAnglePairedEnergy
import AdS4CFT3.TwistedABJMActualEqualAngleFullShortKernel
/-! # Actual long-range step and integer Bethe-label cancellation

For an arbitrary finite radial configuration, subtract the
integer-label linear functional from the true long-range
matter step. The resulting residual is nonnegative, exactly
zero on radially increasing label order, and is the sum of
positive defects of inverted pairs. Thus no actual radial
ordering is required for the lower estimate. In the original
paired Yang--Yang energy the remaining terms are precisely
the genuine wall-uniform short-range kernel and physical
level/angular coupling. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset
variable {N:ℕ}

def actualEqualRadialStepDefect(x:ActualPairedRealPoint N):ℝ:=
  (∑i:Fin N,∑j:Fin N,max (x j-x i) 0)+∑i:Fin N,((N:ℝ)-2*(i.val:ℝ)-1)*x i

theorem actual_equal_radial_ordered_step_sum(x:ActualPairedRealPoint N):
    (∑i:Fin N,∑j:Fin N,if i<j then x j-x i else 0)=
      ∑i:Fin N,(2*(i.val:ℝ)+1-(N:ℝ))*x i:=by
  have split(i j:Fin N):(if i<j then x j-x i else 0)=
      (if i<j then x j else 0)-(if i<j then x i else 0):=by
    split <;> simp_all
  have below(j:Fin N):(∑i:Fin N,if i<j then x j else 0)=(j.val:ℝ)*x j:=by
    rw [←Finset.sum_filter,show univ.filter (fun i:Fin N=>i<j)=Finset.Iio j by ext u;simp,sum_const,nsmul_eq_mul,Fin.card_Iio]
  have above(i:Fin N):(∑j:Fin N,if i<j then x i else 0)=((N:ℝ)-1-(i.val:ℝ))*x i:=by
    rw [←Finset.sum_filter,show univ.filter (fun j:Fin N=>i<j)=Finset.Ioi i by ext u;simp,sum_const,nsmul_eq_mul,Fin.card_Ioi]
    have h:=i.isLt
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  simp_rw [split,Finset.sum_sub_distrib,above]
  rw [Finset.sum_comm (f:=fun i j:Fin N=>if i<j then x j else 0)]
  simp_rw [below]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem actual_equal_step_defect_nonneg(x:ActualPairedRealPoint N):
    0≤actualEqualRadialStepDefect x:=by
  have H:(∑i:Fin N,∑j:Fin N,if i<j then x j-x i else 0)≤
      ∑i:Fin N,∑j:Fin N,max (x j-x i) 0:=by
    apply Finset.sum_le_sum;intro i _
    apply Finset.sum_le_sum;intro j _
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [actual_equal_radial_ordered_step_sum] at H
  have E:(∑i:Fin N,(2*(i.val:ℝ)+1-(N:ℝ))*x i)= -(∑i:Fin N,((N:ℝ)-2*(i.val:ℝ)-1)*x i):=by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro i _
    ring
  unfold actualEqualRadialStepDefect
  linarith

theorem actual_equal_step_defect_zero_sorted(x:ActualPairedRealPoint N)(M:Monotone x):
    actualEqualRadialStepDefect x=0:=by
  have H(i j:Fin N):max (x j-x i) 0=(if i<j then x j-x i else 0):=by
    by_cases h:i<j
    · rw [if_pos h,max_eq_left (sub_nonneg.mpr (M h.le))]
    · rw [if_neg h,max_eq_right (sub_nonpos.mpr (M (le_of_not_gt h)))]
  unfold actualEqualRadialStepDefect
  simp_rw [H,actual_equal_radial_ordered_step_sum]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _=>by ring

def actualEqualShortPairEnergy(x δ:ActualPairedRealPoint N):ℝ:=
  ∑i:Fin N,∑j:Fin N,actualEqualShortKernel (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)

def actualEqualRenormalizedPairedEnergy(k:ℕ)(x δ:ActualPairedRealPoint N):ℝ:=
  actualEqualPairedEnergy k x δ+(N:ℝ)^2*actualEqualCentralBulkConstant

theorem actual_equal_paired_renormalized_exact(k:ℕ)(x δ:ActualPairedRealPoint N):
    actualEqualRenormalizedPairedEnergy k x δ=
      actualEqualRadialStepDefect x+actualEqualShortPairEnergy x δ-
        (k:ℝ)/(2*Real.pi)*(∑i:Fin N,δ i*x i):=by
  have P(i j:Fin N):actualPrincipalJointPairPotential actualEqualPrincipalAngles
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)=
      max (x j-x i) 0+actualEqualShortKernel (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)-
      actualEqualCentralBulkConstant:=by
    unfold actualEqualShortKernel actualPairedRadialDiff
    ring
  have L(i:Fin N):actualPairedEqualLinear k δ i*x i=
      ((N:ℝ)-2*(i.val:ℝ)-1)*x i-(k:ℝ)/(2*Real.pi)*(δ i*x i):=by
    unfold actualPairedEqualLinear
    ring
  unfold actualEqualRenormalizedPairedEnergy actualEqualPairedEnergy actualEqualRadialStepDefect actualEqualShortPairEnergy
  simp only [P,L,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem actual_equal_short_pair_energy_nonnegative(x δ:ActualPairedRealPoint N)(A:δ∈actualPairedAllowed N):
    0≤actualEqualShortPairEnergy x δ:=by
  unfold actualEqualShortPairEnergy
  exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>
    (actual_equal_short_kernel_full_bounds _ _ (actual_paired_angle_allowed_avg δ A i j)).1

#print axioms actual_equal_step_defect_nonneg
#print axioms actual_equal_step_defect_zero_sorted
#print axioms actual_equal_paired_renormalized_exact
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
