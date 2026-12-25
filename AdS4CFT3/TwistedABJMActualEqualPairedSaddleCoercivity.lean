import AdS4CFT3.TwistedABJMActualEqualAnglePairedEnergy
import AdS4CFT3.TwistedABJMActualPrincipalTriangularPhaseCapacity
import Mathlib.Data.Fin.Rev
/-! # Actual paired energy has a finite radial box independent of angle cutoff

Choose the explicit strictly interior triangular capacities, with
paired angular trial δ_i=(2π/k)·mix·(N−2i−1). It is odd under
index reversal, lies in a fixed interior half-angle box, and the
original physical linear CS/label term is exactly the difference
of its row and column margins. Hence at this true fixed angle
the paired saddle energy is the sum of the already proven
coercive radial phase primitives plus a finite actual constant.

The odd radial sector removes the common translation: every
|x_i| is half the corresponding mirrored pair difference. Thus
any radial configuration whose energy at this one true angular
trial is ≤0 has an explicit norm bound. This will give a uniform
interior radial minimizer for the truncated physical angle boxes.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset MeasureTheory
variable {N k:ℕ}

def actualPairedOdd(x:ActualPairedRealPoint N):Prop:=∀i:Fin N,x i.rev= -x i

def actualEqualPairedTrialAngle(k:ℕ)(mix:ℝ):ActualPairedRealPoint N:=
  fun i=>(2*Real.pi/(k:ℝ))*mix*((N:ℝ)-2*(i.val:ℝ)-1)

theorem actual_paired_rev_val_real(i:Fin N):
    (i.rev.val:ℝ)=(N:ℝ)-1-(i.val:ℝ):=by
  have E:(i.rev.val:ℤ)=(N:ℤ)-1-(i.val:ℤ):=by rw [Fin.val_rev];omega
  exact_mod_cast E

theorem actual_equal_paired_trial_angle_odd(k:ℕ)(mix:ℝ):
    actualPairedOdd (actualEqualPairedTrialAngle (N:=N) k mix):=by
  intro i
  unfold actualEqualPairedTrialAngle
  rw [actual_paired_rev_val_real]
  ring

theorem actual_equal_paired_trial_angle_bound(hk:0<k)(mix:ℝ)(L:0≤mix)
    (U:(2*Real.pi/(k:ℝ))*mix*(N:ℝ)≤Real.pi/4)(i:Fin N):
    |actualEqualPairedTrialAngle k mix i|≤Real.pi/4:=by
  unfold actualEqualPairedTrialAngle
  have E:|(N:ℝ)-2*(i.val:ℝ)-1|≤(N:ℝ):=by
    have A:(i.val:ℝ)+1≤N:=by exact_mod_cast (show i.val+1≤N by omega)
    have B:0≤(i.val:ℝ):=by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,abs_mul,abs_of_nonneg L,abs_of_nonneg (show 0≤2*Real.pi/(k:ℝ) by positivity)]
  exact (mul_le_mul_of_nonneg_left E (by positivity)).trans U

theorem actual_equal_paired_trial_angle_exists(hk:0<k)(hN:0<N):
    ∃mix:ℝ,0<mix∧mix≤1/2∧
      (∀i:Fin N,|actualEqualPairedTrialAngle k mix i|≤Real.pi/4)∧
      actualEqualPairedTrialAngle (N:=N) k mix∈actualPairedAllowed N∧
      actualPairedOdd (actualEqualPairedTrialAngle (N:=N) k mix):=by
  let mix:=min (1/2:ℝ) ((k:ℝ)/(8*(N:ℝ)))
  have k0:0<(k:ℝ):=by exact_mod_cast hk
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have L:0<mix:=lt_min (by norm_num) (by positivity)
  have U:mix≤1/2:=min_le_left _ _
  have M:mix≤(k:ℝ)/(8*(N:ℝ)):=min_le_right _ _
  have V:(2*Real.pi/(k:ℝ))*mix*(N:ℝ)≤Real.pi/4:=by
    calc
      _≤(2*Real.pi/(k:ℝ))*((k:ℝ)/(8*(N:ℝ)))*(N:ℝ):=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left M (by positivity)) n0.le
      _=_:=by field_simp [k0.ne',n0.ne'];ring
  have A(i:Fin N):|actualEqualPairedTrialAngle k mix i|≤Real.pi/4:=actual_equal_paired_trial_angle_bound hk mix L.le V i
  refine ⟨mix,L,U,A,fun i=>?_,actual_equal_paired_trial_angle_odd k mix⟩
  rw [actual_equal_principal_allowed]
  have E:=abs_le.mp (A i)
  exact ⟨by linarith [E.1,Real.pi_pos],by linarith [E.2,Real.pi_pos]⟩

theorem actual_equal_paired_trial_linear_margin(hk:0<k)(mix:ℝ)(i:Fin N):
    actualPairedEqualLinear k (actualEqualPairedTrialAngle k mix) i=
      (∑j:Fin N,actualTriangularPhaseCapacity mix i j)-∑j:Fin N,actualTriangularPhaseCapacity mix j i:=by
  rw [actual_triangular_capacity_row,actual_triangular_capacity_column]
  unfold actualPairedEqualLinear actualEqualPairedTrialAngle
  have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  field_simp [K,Real.pi_ne_zero] <;>ring

theorem actual_equal_paired_trial_linear_cancel(hk:0<k)(mix:ℝ)(x:ActualPairedRealPoint N):
    (∑i:Fin N,∑j:Fin N,actualTriangularPhaseCapacity mix i j*actualPairedRadialDiff x i j)+
      (∑i:Fin N,actualPairedEqualLinear k (actualEqualPairedTrialAngle k mix) i*x i)=0:=by
  unfold actualPairedRadialDiff
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  have E:(∑i:Fin N,∑j:Fin N,actualTriangularPhaseCapacity mix i j*x j)=
      ∑j:Fin N,(∑i:Fin N,actualTriangularPhaseCapacity mix i j)*x j:=by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [E]
  simp_rw [←Finset.sum_mul,actual_equal_paired_trial_linear_margin hk mix,sub_mul,Finset.sum_sub_distrib]
  abel

theorem actual_equal_paired_joint_primitive(α q t:ℝ)(A:α∈actualPrincipalAllowedAngles actualEqualPrincipalAngles):
    actualPrincipalJointPairPotential actualEqualPrincipalAngles t α=
      actualFixedAngleRadialPrimitive actualEqualPrincipalAngles α q t+q*t+
      actualPrincipalJointPairPotential actualEqualPrincipalAngles 0 α:=by
  have C:=actual_fixed_angle_phase_occupancy_continuous actualEqualPrincipalAngles α
    ((actual_allowed_angle_strip _ _ _).mpr A)
  have I:IntervalIntegrable (actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles α) volume 0 t:=C.intervalIntegrable _ _
  have K:IntervalIntegrable (fun _:ℝ=>q) volume 0 t:=continuous_const.intervalIntegrable _ _
  have E:actualFixedAngleRadialPrimitive actualEqualPrincipalAngles α q t=
      actualFixedAngleRadialPrimitive actualEqualPrincipalAngles α 0 t-q*t:=by
    unfold actualFixedAngleRadialPrimitive
    rw [intervalIntegral.integral_sub I K,intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    ring
  unfold actualPrincipalJointPairPotential
  rw [E]
  have Z:actualFixedAngleRadialPrimitive actualEqualPrincipalAngles α 0 0=0:=by simp [actualFixedAngleRadialPrimitive]
  rw [Z]
  ring

theorem actual_equal_paired_trial_energy_decomposition(hk:0<k)(mix:ℝ)(x:ActualPairedRealPoint N)
    (A:actualEqualPairedTrialAngle (N:=N) k mix∈actualPairedAllowed N):
    actualEqualPairedEnergy k x (actualEqualPairedTrialAngle k mix)=
      (∑i:Fin N,∑j:Fin N,actualFixedAngleRadialPrimitive actualEqualPrincipalAngles
        (actualPairedAngleAvg (actualEqualPairedTrialAngle k mix) i j)
        (actualTriangularPhaseCapacity mix i j) (actualPairedRadialDiff x i j))+
      actualEqualPairedEnergy k (0:ActualPairedRealPoint N) (actualEqualPairedTrialAngle k mix):=by
  let δ:=actualEqualPairedTrialAngle (N:=N) k mix
  let q:=actualTriangularPhaseCapacity (N:=N) mix
  have H(i j:Fin N):actualPrincipalJointPairPotential actualEqualPrincipalAngles (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)=
      actualFixedAngleRadialPrimitive actualEqualPrincipalAngles (actualPairedAngleAvg δ i j) (q i j) (actualPairedRadialDiff x i j)+
      q i j*actualPairedRadialDiff x i j+actualPrincipalJointPairPotential actualEqualPrincipalAngles 0 (actualPairedAngleAvg δ i j):=
    actual_equal_paired_joint_primitive _ _ _ (actual_paired_angle_allowed_avg δ A i j)
  have L:=actual_equal_paired_trial_linear_cancel hk mix x
  change actualEqualPairedEnergy k x δ=(∑i:Fin N,∑j:Fin N,actualFixedAngleRadialPrimitive actualEqualPrincipalAngles
    (actualPairedAngleAvg δ i j) (q i j) (actualPairedRadialDiff x i j))+actualEqualPairedEnergy k 0 δ
  unfold actualEqualPairedEnergy
  simp_rw [H,Finset.sum_add_distrib]
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,actualPairedRadialDiff,sub_self]
  change (∑i:Fin N,∑j:Fin N,q i j*actualPairedRadialDiff x i j)+
    (∑i:Fin N,actualPairedEqualLinear k δ i*x i)=0 at L
  unfold actualPairedRadialDiff at L
  linarith

def actualPairedRadialVariation(x:ActualPairedRealPoint N):ℝ:=
  ∑i:Fin N,∑j:Fin N,|actualPairedRadialDiff x i j|

theorem actual_equal_paired_trial_energy_coercive(hk:0<k){mix:ℝ}(L:0<mix)(U:mix≤1)
    (x:ActualPairedRealPoint N)(A:actualEqualPairedTrialAngle (N:=N) k mix∈actualPairedAllowed N):
    (mix/2)*actualPairedRadialVariation x-2*(N:ℝ)^2+
      actualEqualPairedEnergy k (0:ActualPairedRealPoint N) (actualEqualPairedTrialAngle k mix)≤
        actualEqualPairedEnergy k x (actualEqualPairedTrialAngle k mix):=by
  rw [actual_equal_paired_trial_energy_decomposition hk mix x A]
  have C (i j:Fin N):mix/2≤actualTriangularPhaseCapacity mix i j∧mix/2≤1-actualTriangularPhaseCapacity mix i j:=by
    have H:=actual_triangular_capacity_base_range i j
    unfold actualTriangularPhaseCapacity
    have A:=mul_nonneg (show 0≤1-mix by linarith) H.1
    have B:=mul_le_mul_of_nonneg_left H.2 (show 0≤1-mix by linarith)
    constructor <;>linarith
  have E(i j:Fin N):(mix/2)*|actualPairedRadialDiff x i j|-2≤
      actualFixedAngleRadialPrimitive actualEqualPrincipalAngles (actualPairedAngleAvg (actualEqualPairedTrialAngle k mix) i j)
        (actualTriangularPhaseCapacity mix i j) (actualPairedRadialDiff x i j):=
    actual_fixed_angle_radial_primitive_coercive _ _ _ actual_equal_principal_angles_balanced
      ((actual_allowed_angle_strip _ _ _).mpr (actual_paired_angle_allowed_avg _ A i j)) (C i j).1 (C i j).2 _
  have S:(∑i:Fin N,∑j:Fin N,((mix/2)*|actualPairedRadialDiff x i j|-2))≤
      ∑i:Fin N,∑j:Fin N,actualFixedAngleRadialPrimitive actualEqualPrincipalAngles
        (actualPairedAngleAvg (actualEqualPairedTrialAngle k mix) i j) (actualTriangularPhaseCapacity mix i j)
        (actualPairedRadialDiff x i j):=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>E i j))
  simp_rw [Finset.sum_sub_distrib,←Finset.mul_sum] at S
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at S
  unfold actualPairedRadialVariation
  nlinarith

theorem actual_paired_odd_norm_variation_bound(x:ActualPairedRealPoint N)(H:actualPairedOdd x):
    2*‖x‖≤actualPairedRadialVariation x:=by
  have P:0≤actualPairedRadialVariation x:=sum_nonneg (fun i _=>sum_nonneg (fun j _=>abs_nonneg _))
  have E:‖x‖≤actualPairedRadialVariation x/2:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    have V:|actualPairedRadialDiff x i i.rev|≤actualPairedRadialVariation x:=by
      unfold actualPairedRadialVariation
      exact (single_le_sum (f:=fun j:Fin N=>|actualPairedRadialDiff x i j|) (fun _ _=>abs_nonneg _) (mem_univ i.rev)).trans
        (single_le_sum (f:=fun u:Fin N=>∑j:Fin N,|actualPairedRadialDiff x u j|) (fun _ _=>sum_nonneg (fun _ _=>abs_nonneg _)) (mem_univ i))
    unfold actualPairedRadialDiff at V
    rw [H i,show -x i-x i= -2*x i by ring,abs_mul,show |(-2:ℝ)|=2 by norm_num] at V
    linarith
  linarith

theorem actual_equal_paired_trial_radial_sublevel(hk:0<k){mix:ℝ}(L:0<mix)(U:mix≤1)
    (A:actualEqualPairedTrialAngle (N:=N) k mix∈actualPairedAllowed N)(x:ActualPairedRealPoint N)
    (Odd:actualPairedOdd x)(E:actualEqualPairedEnergy k x (actualEqualPairedTrialAngle k mix)≤0):
    ‖x‖≤(2*(N:ℝ)^2-actualEqualPairedEnergy k (0:ActualPairedRealPoint N) (actualEqualPairedTrialAngle k mix))/mix:=by
  have F:=(actual_equal_paired_trial_energy_coercive hk L U x A).trans E
  have H:=mul_le_mul_of_nonneg_left (actual_paired_odd_norm_variation_bound x Odd) (show 0≤mix/2 by positivity)
  apply (le_div_iff₀ L).mpr
  nlinarith [H,F]

#print axioms actual_equal_paired_trial_energy_coercive
#print axioms actual_equal_paired_trial_radial_sublevel
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
