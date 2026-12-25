import AdS4CFT3.TwistedABJMActualEqualPhysicalEnergyCap
/-! # Actual physical rank-scaled first moment and collision bounds

The genuine angular maximum can be evaluated at two physical
strict angular trials. The center trial controls radial
collisions (without a spacing hypothesis); a sign trial with
angles ± pi/4 makes the level coupling exactly k times the
first radial moment / 8. Both controls follow from the actual
global saddle energy cap and positivity of the true interaction.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset
variable {N k:ℕ}

def actualEqualPhysicalSignTrial(x:ActualPairedRealPoint N):ActualPairedRealPoint N:=
  fun i=>if 0≤x i then -Real.pi/4 else Real.pi/4

theorem actual_equal_physical_sign_trial_allowed(x:ActualPairedRealPoint N):
    actualEqualPhysicalSignTrial x∈actualPairedAllowed N:=by
  intro i
  rw [actual_equal_principal_allowed]
  unfold actualEqualPhysicalSignTrial
  split <;> constructor <;> linarith [Real.pi_pos]

theorem actual_equal_physical_sign_trial_coupling(k:ℕ)(x:ActualPairedRealPoint N):
    -(k:ℝ)/(2*Real.pi)*(∑i:Fin N,actualEqualPhysicalSignTrial x i*x i)=
      (k:ℝ)/8*(∑i:Fin N,|x i|):=by
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold actualEqualPhysicalSignTrial
  split
  · rename_i h
    rw [abs_of_nonneg h]
    field_simp [Real.pi_ne_zero]
    <;> ring
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)]
    field_simp [Real.pi_ne_zero]
    <;> ring

theorem actual_equal_physical_first_moment(hN:0<N)(hk:0<k)
    (S:ActualEqualPairedControlledSaddle N k):
    (∑i:Fin N,|S.x i|)≤(8*actualEqualEnergyCapConstant k/(k:ℝ))*(N:ℝ)*Real.sqrt (N:ℝ):=by
  let ε:=actualEqualPhysicalSignTrial S.x
  have A:=actual_equal_physical_sign_trial_allowed S.x
  have H:=actual_equal_paired_true_angle_comparison hN S ε A
  have G:=actual_equal_step_defect_nonneg S.x
  have K:=actual_equal_short_pair_energy_nonnegative S.x ε A
  rw [actual_equal_paired_renormalized_exact,sub_eq_add_neg,←neg_mul,←neg_div] at H
  change actualEqualRadialStepDefect S.x+actualEqualShortPairEnergy S.x ε+
    -(k:ℝ)/(2*Real.pi)*(∑i:Fin N,ε i*S.x i)≤_ at H
  dsimp only [ε] at H
  rw [actual_equal_physical_sign_trial_coupling k S.x] at H
  have T:((k:ℝ)/8)*(∑i:Fin N,|S.x i|)≤actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ):=by linarith
  have k0:0<(k:ℝ):=by exact_mod_cast hk
  rw [show (8*actualEqualEnergyCapConstant k/(k:ℝ))*(N:ℝ)*Real.sqrt (N:ℝ)=
    (actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ))/((k:ℝ)/8) by
      field_simp [ne_of_gt k0] <;> ring,le_div_iff₀ (by positivity:(0:ℝ)<(k:ℝ)/8)]
  simpa only [mul_comm] using T

def actualEqualCentralPairEnergy(x:ActualPairedRealPoint N):ℝ:=
  ∑i:Fin N,∑j:Fin N,actualEqualCentralShortKernel (x j-x i)

theorem actual_equal_physical_central_pair_cap(hN:0<N)(S:ActualEqualPairedControlledSaddle N k):
    actualEqualCentralPairEnergy S.x≤actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ):=by
  have A:(0:ActualPairedRealPoint N)∈actualPairedAllowed N:=fun _=>actual_equal_zero_allowed
  have H:=actual_equal_paired_true_angle_comparison hN S 0 A
  rw [actual_equal_paired_renormalized_exact] at H
  have K:actualEqualShortPairEnergy S.x 0=actualEqualCentralPairEnergy S.x:=by
    unfold actualEqualShortPairEnergy actualEqualCentralPairEnergy
    simp [actualPairedAngleAvg,actualPairedRadialDiff,actual_equal_short_kernel_center]
  rw [K] at H
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,mul_zero,sub_zero] at H
  linarith [actual_equal_step_defect_nonneg S.x]

theorem actual_equal_physical_cluster_bound(hN:0<N)(S:ActualEqualPairedControlledSaddle N k)
    (J:Finset (Fin N))(close:∀i∈J,∀j∈J,|S.x j-S.x i|≤1):
    actualEqualCentralPhaseDefect 2*(J.card:ℝ)^2≤
      actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ):=by
  have L:actualEqualCentralPhaseDefect 2*(J.card:ℝ)^2≤
      ∑i∈J,∑j∈J,actualEqualCentralShortKernel (S.x j-S.x i):=calc
    _=(∑i∈J,∑j∈J,actualEqualCentralPhaseDefect 2):=by simp [nsmul_eq_mul];ring
    _≤_:=Finset.sum_le_sum fun i hi=>Finset.sum_le_sum fun j hj=>
      actual_equal_central_local_kernel_floor _ (close i hi j hj)
  have M:(∑i∈J,∑j∈J,actualEqualCentralShortKernel (S.x j-S.x i))≤actualEqualCentralPairEnergy S.x:=by
    unfold actualEqualCentralPairEnergy
    calc
      _≤∑i∈J,∑j:Fin N,actualEqualCentralShortKernel (S.x j-S.x i):=
        Finset.sum_le_sum fun i _=>Finset.sum_le_sum_of_subset_of_nonneg (subset_univ J)
          (fun j _ _=>(actual_equal_central_kernel_bounds _).1)
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (subset_univ J)
        (fun i _ _=>Finset.sum_nonneg fun j _=>(actual_equal_central_kernel_bounds _).1)
  exact L.trans (M.trans (actual_equal_physical_central_pair_cap hN S))

theorem actual_equal_physical_cluster_card(hN:0<N)(S:ActualEqualPairedControlledSaddle N k)
    (J:Finset (Fin N))(close:∀i∈J,∀j∈J,|S.x j-S.x i|≤1):
    (J.card:ℝ)≤Real.sqrt
      (actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ)/actualEqualCentralPhaseDefect 2):=by
  have c0:=actual_equal_central_defect_positive 2
  have H:=actual_equal_physical_cluster_bound hN S J close
  have E:(J.card:ℝ)^2≤actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ)/
      actualEqualCentralPhaseDefect 2:=by
    rw [le_div_iff₀ c0];simpa only [mul_comm] using H
  have F:=Real.sqrt_le_sqrt E
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (show 0≤(J.card:ℝ) by positivity)] at F
  exact F

#print axioms actual_equal_physical_first_moment
#print axioms actual_equal_physical_central_pair_cap
#print axioms actual_equal_physical_cluster_card
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
