import AdS4CFT3.TwistedABJMActualSplitPhysicalCommonOffset
import AdS4CFT3.TwistedABJMActualEqualLongRangeGap
import AdS4CFT3.TwistedABJMActualEqualSqrtMesh
import AdS4CFT3.TwistedABJMActualSplitPairedSion
/-! # Actual N^(3/2) trial cap in the general physical split chamber

Center the square-root trial lattice by its exact finite mean.
This preserves original spacings and cancels the long-range
label step. The actual natural split pair kernel has the same
angle-independent additive offset throughout the true asymmetric
strict box. Its wall-uniform upper estimate and the original
physical CS phase d+delta give a rank-uniform energy cap.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set
variable {N k:ℕ} {A B d α:ℝ}

def actualSplitPhysicalMeshMean(N:ℕ):ℝ:=(∑i:Fin N,actualEqualSqrtMesh N i)/(N:ℝ)
def actualSplitPhysicalMesh(N:ℕ):ActualPairedRealPoint N:=fun i=>actualEqualSqrtMesh N i-actualSplitPhysicalMeshMean N
def actualSplitPhysicalPairEnergy(A B:ℝ)(x δ:ActualPairedRealPoint N):ℝ:=
  ∑i:Fin N,∑j:Fin N,actualSplitPhysicalKernel A B (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j)
def actualSplitPhysicalRenorm(k:ℕ)(A B d:ℝ)(x δ:ActualPairedRealPoint N):ℝ:=
  actualSplitPairedEnergy k A B d x δ+(N:ℝ)^2*actualSplitPhysicalBulkOffset A B 0
def actualSplitPhysicalCap(k:ℕ):ℝ:=32/(1-Real.exp (-1))+(k:ℝ)/2

theorem actual_split_physical_cap_pos(k:ℕ):0<actualSplitPhysicalCap k:=by
  have D:0<1-Real.exp (-1):=by rw [sub_pos,←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num)
  unfold actualSplitPhysicalCap
  positivity

theorem actual_split_physical_mesh_mean_zero(hN:0<N):actualSplitPhysicalMesh N∈actualSplitMeanSet N 0:=by
  have n0:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
  change (∑i:Fin N,actualSplitPhysicalMesh N i)=0
  simp only [actualSplitPhysicalMesh,actualSplitPhysicalMeshMean,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [n0] <;> ring

theorem actual_split_physical_mesh_monotone(N:ℕ):Monotone (actualSplitPhysicalMesh N):=by
  intro i j h
  exact sub_le_sub_right (actual_equal_sqrt_mesh_monotone N h) _

theorem actual_split_physical_mesh_bound(hN:0<N)(i:Fin N):
    |actualSplitPhysicalMesh N i|≤Real.sqrt (N:ℝ):=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have L(j:Fin N):0≤actualEqualSqrtMesh N j:=by unfold actualEqualSqrtMesh;positivity
  have U(j:Fin N):actualEqualSqrtMesh N j≤Real.sqrt (N:ℝ):=
    (le_abs_self _).trans (actual_equal_sqrt_mesh_bound hN j)
  have M0:0≤actualSplitPhysicalMeshMean N:=div_nonneg (Finset.sum_nonneg fun j _=>L j) n0.le
  have M1:actualSplitPhysicalMeshMean N≤Real.sqrt (N:ℝ):=by
    unfold actualSplitPhysicalMeshMean
    rw [div_le_iff₀ n0]
    calc
      _≤∑j:Fin N,Real.sqrt (N:ℝ):=Finset.sum_le_sum fun j _=>U j
      _=_:=by simp [nsmul_eq_mul,mul_comm]
  unfold actualSplitPhysicalMesh
  exact abs_le.mpr ⟨by linarith [L i,M1],by linarith [U i,M0]⟩

theorem actual_split_physical_mesh_pair_cap(hN:0<N)
    (P:actualSplitNaturalParameters A B)(δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B):
    actualSplitPhysicalPairEnergy A B (actualSplitPhysicalMesh N) δ≤
      (32/(1-Real.exp (-1)))*(N:ℝ)*Real.sqrt (N:ℝ):=by
  have H(i:Fin N):(∑j:Fin N,actualSplitPhysicalKernel A B (actualPairedAngleAvg δ i j)
      (actualPairedRadialDiff (actualSplitPhysicalMesh N) i j))≤
      32*Real.sqrt (N:ℝ)/(1-Real.exp (-1)):=by
    calc
      _≤∑j:Fin N,8*Real.exp (-|actualEqualSqrtMesh N j-actualEqualSqrtMesh N i|):=by
        apply Finset.sum_le_sum
        intro j _
        have E:= (actual_split_physical_kernel_bounds P (actual_split_paired_angle_allowed_avg A B δ OK i j)
          (actualPairedRadialDiff (actualSplitPhysicalMesh N) i j)).2
        rw [show actualPairedRadialDiff (actualSplitPhysicalMesh N) i j=
          actualEqualSqrtMesh N j-actualEqualSqrtMesh N i by unfold actualPairedRadialDiff actualSplitPhysicalMesh;ring] at E ⊢
        exact E
      _=8*∑j:Fin N,Real.exp (-|actualEqualSqrtMesh N j-actualEqualSqrtMesh N i|):=by rw [Finset.mul_sum]
      _≤_:=by
        convert (mul_le_mul_of_nonneg_left (actual_equal_sqrt_mesh_row hN (actualEqualSqrtMesh N i))
          (by norm_num:(0:ℝ)≤8)) using 1 <;> ring
  unfold actualSplitPhysicalPairEnergy
  calc
    _≤∑i:Fin N,32*Real.sqrt (N:ℝ)/(1-Real.exp (-1)):=Finset.sum_le_sum fun i _=>H i
    _=_:=by simp [nsmul_eq_mul];ring

theorem actual_split_physical_renorm_exact(k:ℕ)(P:actualSplitNaturalParameters A B)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B):
    actualSplitPhysicalRenorm k A B d x δ=
      actualEqualRadialStepDefect x+actualSplitPhysicalPairEnergy A B x δ-
        (k:ℝ)/(2*Real.pi)*(∑i:Fin N,(d+δ i)*x i):=by
  have p(i j:Fin N):actualSplitJointPairPotential A B (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)=
      max (x j-x i) 0+actualSplitPhysicalKernel A B (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j)-
        actualSplitPhysicalBulkOffset A B 0:=by
    have H:=actual_split_physical_pair_common_exact P (actual_split_paired_angle_allowed_avg A B δ OK i j)
      (actualPairedRadialDiff x i j)
    unfold actualPairedRadialDiff at H ⊢
    linarith
  have L(i:Fin N):actualPairedSplitLinear k d δ i*x i=
      ((N:ℝ)-2*(i.val:ℝ)-1)*x i-(k:ℝ)/(2*Real.pi)*((d+δ i)*x i):=by
    unfold actualPairedSplitLinear;ring
  unfold actualSplitPhysicalRenorm actualSplitPairedEnergy actualEqualRadialStepDefect actualSplitPhysicalPairEnergy
  simp only [p,L,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem actual_split_physical_pair_nonneg(P:actualSplitNaturalParameters A B)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B):0≤actualSplitPhysicalPairEnergy A B x δ:=
  Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>
    (actual_split_physical_kernel_bounds P (actual_split_paired_angle_allowed_avg A B δ OK i j) _).1

theorem actual_split_physical_phase_abs(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(H:α∈actualSplitAllowedAngles A B):|d+α|≤Real.pi:=by
  exact abs_le.mpr ⟨by linarith [P.2.1,P.2.2.2,D.2,H.1],
    by linarith [P.2.1,P.2.2.2,D.1,H.2]⟩

theorem actual_split_physical_mesh_level_cap(hN:0<N)(k:ℕ)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)
    (δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B):
    -(k:ℝ)/(2*Real.pi)*(∑i:Fin N,(d+δ i)*actualSplitPhysicalMesh N i)≤
      (k:ℝ)/2*(N:ℝ)*Real.sqrt (N:ℝ):=by
  rw [Finset.mul_sum]
  calc
    _≤∑i:Fin N,(k:ℝ)/2*|actualSplitPhysicalMesh N i|:=by
      apply Finset.sum_le_sum;intro i _
      have E: -((d+δ i)*actualSplitPhysicalMesh N i)≤Real.pi*|actualSplitPhysicalMesh N i|:=calc
        _≤|((d+δ i)*actualSplitPhysicalMesh N i)|:=neg_le_abs _
        _=|d+δ i| * |actualSplitPhysicalMesh N i|:=abs_mul _ _
        _≤_:=mul_le_mul_of_nonneg_right (actual_split_physical_phase_abs P D (OK i)) (abs_nonneg _)
      have F:=mul_le_mul_of_nonneg_left E (by positivity:0≤(k:ℝ)/(2*Real.pi))
      convert F using 1 <;> field_simp [Real.pi_ne_zero] <;> ring
    _≤∑i:Fin N,(k:ℝ)/2*Real.sqrt (N:ℝ):=Finset.sum_le_sum fun i _=>
      mul_le_mul_of_nonneg_left (actual_split_physical_mesh_bound hN i) (by positivity)
    _=_:=by simp [nsmul_eq_mul];ring

theorem actual_split_physical_mesh_renorm_cap(hN:0<N)(k:ℕ)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)
    (δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B):
    actualSplitPhysicalRenorm k A B d (actualSplitPhysicalMesh N) δ≤
      actualSplitPhysicalCap k*(N:ℝ)*Real.sqrt (N:ℝ):=by
  rw [actual_split_physical_renorm_exact k P _ δ OK,
    actual_equal_step_defect_zero_sorted _ (actual_split_physical_mesh_monotone N),zero_add]
  have H:=actual_split_physical_mesh_pair_cap hN P δ OK
  have J:=actual_split_physical_mesh_level_cap hN k P D δ OK
  unfold actualSplitPhysicalCap
  convert add_le_add H J using 1 <;> ring

#print axioms actual_split_physical_mesh_renorm_cap
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
