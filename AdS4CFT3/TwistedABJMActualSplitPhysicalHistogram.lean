import AdS4CFT3.TwistedABJMActualSplitPhysicalFirstMoment
import AdS4CFT3.TwistedABJMActualEqualPhysicalContinuumBudget
import AdS4CFT3.TwistedABJMActualSplitPairedCenteredRows
/-! # True arbitrary split physical radial histogram L² bound

The actual angular comparison at the strict interior physical
mean -d has vanishing physical CS phase. Its positive short
kernel controls all pairs in a literal unit cell. This estimates
the squared bin occupations of the original physical shifted
radial roots, even though the actual nonlinear angular profile
may approach either physical wall at large rank. No uniform
all-angle positive floor is claimed.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset
variable {N k:ℕ} {A B d:ℝ}

def actualSplitPhysicalCenterPair(A B d:ℝ)(x:ActualPairedRealPoint N):ℝ:=
  ∑i:Fin N,∑j:Fin N,actualSplitPhysicalKernel A B (-d) (x j-x i)

theorem actual_split_physical_center_pair_cap(hN:0<N)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(S:ActualSplitControlledSaddle N k A B d):
    actualSplitPhysicalCenterPair A B d S.x≤actualSplitPhysicalCap k*(N:ℝ)*Real.sqrt (N:ℝ):=by
  let ε:ActualPairedRealPoint N:=fun _=> -d
  have OK:ε∈actualSplitFullAngleSet N A B d:=⟨fun _=>D,by
    change (∑i:Fin N,-d)= -(N:ℝ)*d
    simp [nsmul_eq_mul,mul_neg,neg_mul]⟩
  have H:=actual_split_physical_true_angle_cap hN P D S ε OK
  rw [actual_split_physical_renorm_exact k P S.x ε OK.1] at H
  have E:actualSplitPhysicalPairEnergy A B S.x ε=actualSplitPhysicalCenterPair A B d S.x:=by
    unfold actualSplitPhysicalPairEnergy actualSplitPhysicalCenterPair
    simp only [actualPairedRadialDiff,actualPairedAngleAvg,ε,show (-d+-d)/2= -d by ring]
  rw [E] at H
  dsimp only [ε] at H
  simp only [add_neg_cancel,mul_zero,zero_mul,sum_const_zero,sub_zero] at H
  linarith [actual_equal_step_defect_nonneg S.x]

theorem actual_split_physical_center_pair_shift(A B d c:ℝ)(x:ActualPairedRealPoint N):
    actualSplitPhysicalCenterPair A B d (actualSplitCommonShift x c)=actualSplitPhysicalCenterPair A B d x:=by
  unfold actualSplitPhysicalCenterPair actualSplitCommonShift
  simp only [show ∀i j:Fin N,x j+c-(x i+c)=x j-x i from fun _ _=>by ring]

theorem actual_split_physical_histogram_generic_identity (x:ActualPairedRealPoint N)(c:ℝ):
    c*(∑m∈actualEqualPhysicalBinSupport x,((actualEqualPhysicalBinFiber x m).card:ℝ)^2)=
      ∑i:Fin N,∑j∈actualEqualPhysicalBinFiber x (actualEqualPhysicalBin x i),c:=by
  have E:=actual_equal_physical_histogram_identity x
  have g0:=actual_equal_central_defect_positive 2
  have H:=congrArg (fun t:ℝ=>(c/actualEqualCentralPhaseDefect 2)*t) E
  have g:(c/actualEqualCentralPhaseDefect 2)*actualEqualCentralPhaseDefect 2=c:=by field_simp [g0.ne']
  change _=_ at H
  rw [←mul_assoc,g] at H
  simp only [Finset.mul_sum,g] at H
  rw [Finset.mul_sum]
  exact H

theorem actual_split_physical_histogram_from_pair(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(x:ActualPairedRealPoint N):
    actualSplitPhysicalDefect A B (-d) 2*
      (∑m∈actualEqualPhysicalBinSupport x,((actualEqualPhysicalBinFiber x m).card:ℝ)^2)≤
      actualSplitPhysicalCenterPair A B d x:=by
  rw [actual_split_physical_histogram_generic_identity]
  unfold actualSplitPhysicalCenterPair
  apply Finset.sum_le_sum
  intro i _
  calc
    _≤∑j∈actualEqualPhysicalBinFiber x (actualEqualPhysicalBin x i),
        actualSplitPhysicalKernel A B (-d) (x j-x i):=
      Finset.sum_le_sum fun j hj=>actual_split_physical_kernel_local_floor P D
        (actual_equal_physical_same_bin_close x ((mem_filter.mp hj).2.symm))
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _=>(actual_split_physical_kernel_bounds P D _).1)

theorem actual_split_physical_histogram_l2(hN:0<N)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(S:ActualSplitControlledSaddle N k A B d)(c:ℝ):
    (∑m∈actualEqualPhysicalBinSupport (actualSplitCommonShift S.x c),
      ((actualEqualPhysicalBinFiber (actualSplitCommonShift S.x c) m).card:ℝ)^2)≤
      (actualSplitPhysicalCap k/actualSplitPhysicalDefect A B (-d) 2)*(N:ℝ)*Real.sqrt (N:ℝ):=by
  have H:=actual_split_physical_histogram_from_pair P D (actualSplitCommonShift S.x c)
  rw [actual_split_physical_center_pair_shift] at H
  have J:=H.trans (actual_split_physical_center_pair_cap hN P D S)
  rw [show actualSplitPhysicalCap k/actualSplitPhysicalDefect A B (-d) 2*(N:ℝ)*Real.sqrt (N:ℝ)=
      (actualSplitPhysicalCap k*(N:ℝ)*Real.sqrt (N:ℝ))/actualSplitPhysicalDefect A B (-d) 2 by ring,
    le_div_iff₀ (actual_split_physical_defect_pos P D 2),mul_comm]
  exact J

theorem actual_split_physical_histogram_scaled_interval(hN:0<N)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(S:ActualSplitControlledSaddle N k A B d)(c:ℝ)
    {a b:ℝ}(L:a≤b):
    (((actualEqualPhysicalInterval (actualSplitCommonShift S.x c)
      (Real.sqrt (N:ℝ)*a) (Real.sqrt (N:ℝ)*b)).card:ℝ)/(N:ℝ))^2≤
      (actualSplitPhysicalCap k/actualSplitPhysicalDefect A B (-d) 2)*(b-a+2/Real.sqrt (N:ℝ)):=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:=Real.sqrt_pos.mpr n0
  have s2:=Real.sq_sqrt n0.le
  have E:=actual_equal_physical_interval_histogram_card (actualSplitCommonShift S.x c)
    (mul_le_mul_of_nonneg_left L s0.le)
  have U:=actual_split_physical_histogram_l2 hN P D S c
  have Q:=E.trans (mul_le_mul_of_nonneg_left U (by nlinarith [mul_nonneg s0.le (sub_nonneg.mpr L)]))
  rw [div_pow,div_le_iff₀ (by positivity)]
  have N2:(N:ℝ)^2=Real.sqrt (N:ℝ)*(N:ℝ)*Real.sqrt (N:ℝ):=by
    calc
      _=(N:ℝ)*(Real.sqrt (N:ℝ))^2:=by rw [s2];ring
      _=_:=by ring
  have ID:(actualSplitPhysicalCap k/actualSplitPhysicalDefect A B (-d) 2)*
      (b-a+2/Real.sqrt (N:ℝ))*(N:ℝ)^2=
      (Real.sqrt (N:ℝ)*b-Real.sqrt (N:ℝ)*a+2)*
        (actualSplitPhysicalCap k/actualSplitPhysicalDefect A B (-d) 2*(N:ℝ)*Real.sqrt (N:ℝ)):=by
    rw [N2]
    field_simp [ne_of_gt s0] <;> ring
  rw [ID]
  exact Q

#print axioms actual_split_physical_histogram_l2
#print axioms actual_split_physical_histogram_scaled_interval
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
