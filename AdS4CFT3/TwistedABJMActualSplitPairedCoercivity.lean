import AdS4CFT3.TwistedABJMActualSplitPairedEnergy
import AdS4CFT3.TwistedABJMActualEqualPairedSaddleCoercivity
import Mathlib.Analysis.Convex.Jensen
/-! # Strict capacities for the actual split finite-rank saddle
A shifted triangular angular trial fits the true natural strip because
the physical zero pair phase lies in its interior after centering.
Its original CS label coefficient is exactly the capacity margin.
The resulting actual energy is uniformly radial-coercive on the
mean-zero subspace, with a cutoff-independent upper energy at x=0.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset MeasureTheory Set
variable {N k:ℕ}

def actualSplitPairedTrialAngle(k:ℕ)(d mix:ℝ):ActualPairedRealPoint N:=
  fun i=>actualEqualPairedTrialAngle k mix i-d

theorem actual_split_paired_trial_sum(k:ℕ)(d mix:ℝ):
    ∑i:Fin N,actualSplitPairedTrialAngle k d mix i=-(N:ℝ)*d:=by
  let t:=actualEqualPairedTrialAngle (N:=N) k mix
  have Odd:=actual_equal_paired_trial_angle_odd (N:=N) k mix
  have E:(∑i:Fin N,t i.rev)=∑i:Fin N,t i:=by
    exact Equiv.sum_comp Fin.revPerm t
  have Z:∑i:Fin N,t i=0:=by
    simp_rw [show ∀i:Fin N,t i.rev= -t i from Odd,Finset.sum_neg_distrib] at E
    linarith
  unfold actualSplitPairedTrialAngle
  rw [Finset.sum_sub_distrib]
  change (∑i:Fin N,t i)-_=_
  rw [Z]
  simp

theorem actual_split_paired_trial_exists(A B d:ℝ)(D:-d∈actualSplitAllowedAngles A B)
    (hk:0<k)(hN:0<N):
    ∃mix:ℝ,0<mix∧mix≤1/2∧
      actualSplitPairedTrialAngle (N:=N) k d mix∈actualSplitPairedAllowed N A B:=by
  let m:=min (A+d) (B-d)
  have M:0<m:=lt_min (by linarith [D.2]) (by linarith [D.1])
  let mix:=min (1/2:ℝ) (m*(k:ℝ)/(4*Real.pi*(N:ℝ)))
  have K:0<(k:ℝ):=by exact_mod_cast hk
  have N0:0<(N:ℝ):=by exact_mod_cast hN
  have L:0<mix:=lt_min (by norm_num) (by positivity)
  have U:mix≤1/2:=min_le_left _ _
  have V:(2*Real.pi/(k:ℝ))*mix*(N:ℝ)≤m/2:=by
    calc
      _≤(2*Real.pi/(k:ℝ))*(m*(k:ℝ)/(4*Real.pi*(N:ℝ)))*(N:ℝ):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) N0.le
      _=_:=by field_simp [K.ne',N0.ne',Real.pi_ne_zero];ring
  refine ⟨mix,L,U,fun i=>?_⟩
  have E:|(N:ℝ)-2*(i.val:ℝ)-1|≤(N:ℝ):=by
    have I:(i.val:ℝ)+1≤N:=by exact_mod_cast (show i.val+1≤N by omega)
    have J:0≤(i.val:ℝ):=by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have W:|actualEqualPairedTrialAngle k mix i|≤m/2:=by
    unfold actualEqualPairedTrialAngle
    rw [abs_mul,abs_mul,abs_of_nonneg L.le,abs_of_nonneg (show 0≤2*Real.pi/(k:ℝ) by positivity)]
    exact (mul_le_mul_of_nonneg_left E (by positivity)).trans V
  have H:=abs_le.mp W
  change -B<actualEqualPairedTrialAngle k mix i-d∧actualEqualPairedTrialAngle k mix i-d<A
  exact ⟨by linarith [H.1,min_le_right (A+d) (B-d)],by linarith [H.2,min_le_left (A+d) (B-d)]⟩

theorem actual_split_paired_trial_linear_cancel(d:ℝ)(hk:0<k)(mix:ℝ)(x:ActualPairedRealPoint N):
    (∑i:Fin N,∑j:Fin N,actualTriangularPhaseCapacity mix i j*actualPairedRadialDiff x i j)+
      (∑i:Fin N,actualPairedSplitLinear k d (actualSplitPairedTrialAngle k d mix) i*x i)=0:=by
  have E(i:Fin N):actualPairedSplitLinear k d (actualSplitPairedTrialAngle k d mix) i=
    actualPairedEqualLinear k (actualEqualPairedTrialAngle k mix) i:=by
    unfold actualPairedSplitLinear actualSplitPairedTrialAngle actualPairedEqualLinear
    ring
  simp_rw [E]
  exact actual_equal_paired_trial_linear_cancel hk mix x

theorem actual_split_paired_joint_primitive(A B:ℝ)(P:actualSplitNaturalParameters A B)(α q t:ℝ)(OK:α∈actualSplitAllowedAngles A B):
    actualSplitJointPairPotential A B t α=
      actualSplitNaturalPrimitive A B α q t+q*t+
      actualSplitJointPairPotential A B 0 α:=by
  have C:=actual_split_occupancy_phase_occupancy_continuous A B α P
    ((actual_split_allowed_angle_strip A B _ _).mpr OK)
  have I:IntervalIntegrable (actualSplitNaturalOccupancy A B α) volume 0 t:=C.intervalIntegrable _ _
  have K:IntervalIntegrable (fun _:ℝ=>q) volume 0 t:=continuous_const.intervalIntegrable _ _
  have E:actualSplitNaturalPrimitive A B α q t=
      actualSplitNaturalPrimitive A B α 0 t-q*t:=by
    unfold actualSplitNaturalPrimitive
    rw [intervalIntegral.integral_sub I K,intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    ring
  unfold actualSplitJointPairPotential
  rw [E]
  have Z:actualSplitNaturalPrimitive A B α 0 0=0:=by simp [actualSplitNaturalPrimitive]
  rw [Z]
  ring

theorem actual_split_paired_trial_energy_decomposition(A B d:ℝ)(P:actualSplitNaturalParameters A B)(hk:0<k)(mix:ℝ)(x:ActualPairedRealPoint N)
    (OK:actualSplitPairedTrialAngle (N:=N) k d mix∈actualSplitPairedAllowed N A B):
    actualSplitPairedEnergy k A B d x (actualSplitPairedTrialAngle k d mix)=
      (∑i:Fin N,∑j:Fin N,actualSplitNaturalPrimitive A B
        (actualPairedAngleAvg (actualSplitPairedTrialAngle k d mix) i j)
        (actualTriangularPhaseCapacity mix i j) (actualPairedRadialDiff x i j))+
      actualSplitPairedEnergy k A B d (0:ActualPairedRealPoint N) (actualSplitPairedTrialAngle k d mix):=by
  let δ:=actualSplitPairedTrialAngle (N:=N) k d mix
  let q:=actualTriangularPhaseCapacity (N:=N) mix
  have H(i j:Fin N):actualSplitJointPairPotential A B (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)=
      actualSplitNaturalPrimitive A B (actualPairedAngleAvg δ i j) (q i j) (actualPairedRadialDiff x i j)+
      q i j*actualPairedRadialDiff x i j+actualSplitJointPairPotential A B 0 (actualPairedAngleAvg δ i j):=
    actual_split_paired_joint_primitive A B P _ _ _ (actual_split_paired_angle_allowed_avg A B δ OK i j)
  have L:=actual_split_paired_trial_linear_cancel d hk mix x
  change actualSplitPairedEnergy k A B d x δ=(∑i:Fin N,∑j:Fin N,actualSplitNaturalPrimitive A B
    (actualPairedAngleAvg δ i j) (q i j) (actualPairedRadialDiff x i j))+actualSplitPairedEnergy k A B d 0 δ
  unfold actualSplitPairedEnergy
  simp_rw [H,Finset.sum_add_distrib]
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,actualPairedRadialDiff,sub_self]
  change (∑i:Fin N,∑j:Fin N,q i j*actualPairedRadialDiff x i j)+
    (∑i:Fin N,actualPairedSplitLinear k d δ i*x i)=0 at L
  unfold actualPairedRadialDiff at L
  linarith

theorem actual_split_paired_trial_energy_coercive(A B d:ℝ)(P:actualSplitNaturalParameters A B)(hk:0<k){mix:ℝ}(L:0<mix)(U:mix≤1)
    (x:ActualPairedRealPoint N)(OK:actualSplitPairedTrialAngle (N:=N) k d mix∈actualSplitPairedAllowed N A B):
    (mix/2)*actualPairedRadialVariation x-8*(N:ℝ)^2+
      actualSplitPairedEnergy k A B d (0:ActualPairedRealPoint N) (actualSplitPairedTrialAngle k d mix)≤
        actualSplitPairedEnergy k A B d x (actualSplitPairedTrialAngle k d mix):=by
  rw [actual_split_paired_trial_energy_decomposition A B d P hk mix x OK]
  have C (i j:Fin N):mix/2≤actualTriangularPhaseCapacity mix i j∧mix/2≤1-actualTriangularPhaseCapacity mix i j:=by
    have H:=actual_triangular_capacity_base_range i j
    unfold actualTriangularPhaseCapacity
    have A:=mul_nonneg (show 0≤1-mix by linarith) H.1
    have B:=mul_le_mul_of_nonneg_left H.2 (show 0≤1-mix by linarith)
    constructor <;>linarith
  have E(i j:Fin N):(mix/2)*|actualPairedRadialDiff x i j|-8≤
      actualSplitNaturalPrimitive A B (actualPairedAngleAvg (actualSplitPairedTrialAngle k d mix) i j)
        (actualTriangularPhaseCapacity mix i j) (actualPairedRadialDiff x i j):=
    actual_split_occupancy_radial_primitive_coercive A B _ _ P
      ((actual_split_allowed_angle_strip A B _ _).mpr (actual_split_paired_angle_allowed_avg A B _ OK i j)) (C i j).1 (C i j).2 _
  have S:(∑i:Fin N,∑j:Fin N,((mix/2)*|actualPairedRadialDiff x i j|-8))≤
      ∑i:Fin N,∑j:Fin N,actualSplitNaturalPrimitive A B
        (actualPairedAngleAvg (actualSplitPairedTrialAngle k d mix) i j) (actualTriangularPhaseCapacity mix i j)
        (actualPairedRadialDiff x i j):=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>E i j))
  simp_rw [Finset.sum_sub_distrib,←Finset.mul_sum] at S
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at S
  unfold actualPairedRadialVariation
  nlinarith


theorem actual_split_paired_mean_norm_variation(hN:0<N)(x:ActualPairedRealPoint N)
    (H:∑i:Fin N,x i=0):
    ‖x‖≤actualPairedRadialVariation x:=by
  have P:0≤actualPairedRadialVariation x:=sum_nonneg (fun i _=>sum_nonneg (fun j _=>abs_nonneg _))
  apply (pi_norm_le_iff_of_nonneg P).mpr
  intro i
  rw [Real.norm_eq_abs]
  have N1:1≤(N:ℝ):=by exact_mod_cast hN
  have E:∑j:Fin N,actualPairedRadialDiff x i j= -(N:ℝ)*x i:=by
    unfold actualPairedRadialDiff
    simp only [Finset.sum_sub_distrib,H,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,zero_sub]
    ring
  have V:|(∑j:Fin N,actualPairedRadialDiff x i j)|≤∑j:Fin N,|actualPairedRadialDiff x i j|:=
    Finset.abs_sum_le_sum_abs _ _
  rw [E,abs_mul,abs_neg,abs_of_nonneg (show 0≤(N:ℝ) by positivity)] at V
  exact (le_trans (by nlinarith [abs_nonneg (x i)]) V).trans
    (single_le_sum (f:=fun u:Fin N=>∑j:Fin N,|actualPairedRadialDiff x u j|) (fun _ _=>sum_nonneg (fun _ _=>abs_nonneg _)) (mem_univ i))

theorem actual_split_paired_zero_energy_bound(A B d:ℝ)(P:actualSplitNaturalParameters A B)
    (hN:0<N)(δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)
    (Mean:∑i:Fin N,δ i=-(N:ℝ)*d):
    actualSplitPairedEnergy k A B d 0 δ≤(N:ℝ)^2*actualSplitJointPairPotential A B 0 (-d):=by
  let f:=actualSplitJointPairPotential A B 0
  have HC:=actual_split_joint_pair_angle_concave A B P 0 ⟨neg_neg_of_pos P.2.2.1,P.1⟩
  have N0:0<(N:ℝ):=by exact_mod_cast hN
  have W:∑u:Fin N×Fin N,(1/(N:ℝ)^2)=1:=by
    simp [Fintype.card_prod,nsmul_eq_mul]
    field_simp [N0.ne']
  have H:=HC.le_map_sum (t:=univ) (w:=fun _:Fin N×Fin N=>1/(N:ℝ)^2)
    (p:=fun u:Fin N×Fin N=>actualPairedAngleAvg δ u.1 u.2)
    (fun _ _=>by positivity) W (fun u _=>actual_split_paired_angle_allowed_avg A B δ OK u.1 u.2)
  have E:(∑u:Fin N×Fin N,(1/(N:ℝ)^2) • actualPairedAngleAvg δ u.1 u.2) = -d:=by
    simp only [smul_eq_mul,←Finset.mul_sum,Fintype.sum_prod_type,actualPairedAngleAvg]
    have Q:(∑i:Fin N,∑j:Fin N,(δ i+δ j)/2)= -(N:ℝ)^2*d:=by
      simp_rw [←Finset.sum_div,Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [←Finset.mul_sum,Mean]
      ring
    rw [Q]
    field_simp [N0.ne']
  rw [E] at H
  simp only [smul_eq_mul,←Finset.mul_sum,Fintype.sum_prod_type] at H
  unfold actualSplitPairedEnergy actualPairedRadialDiff
  simp only [Pi.zero_apply,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
  change (∑i:Fin N,∑j:Fin N,f (actualPairedAngleAvg δ i j))≤(N:ℝ)^2*f (-d)
  have T:=mul_le_mul_of_nonneg_left H (sq_nonneg (N:ℝ))
  field_simp [N0.ne'] at T
  nlinarith

#print axioms actual_split_paired_trial_energy_coercive
#print axioms actual_split_paired_mean_norm_variation
#print axioms actual_split_paired_zero_energy_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
