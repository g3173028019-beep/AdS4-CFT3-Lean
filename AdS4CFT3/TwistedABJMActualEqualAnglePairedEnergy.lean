import AdS4CFT3.TwistedABJMActualEqualAnglePairMatter
/-! # Original equal-angle paired finite-rank saddle functional

For real radial values x_i and paired angular differences δ_i,
s_ij=(x_j−x_i)+i(δ_i+δ_j)/2. Use the actual Yang–Yang pair
potential with the genuine physical CS and integer-label linear
term. Its radial dependence is convex; its angular dependence
concave on the true strict principal box. Both continuities and
convexities follow from the actual holomorphic matter derivatives,
not from assuming a saddle or replacing the matter kernel.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set
variable {N:ℕ}
abbrev ActualPairedRealPoint(N:ℕ):=Fin N→ℝ

def actualPairedRadialDiff(x:ActualPairedRealPoint N)(i j:Fin N):ℝ:=x j-x i

def actualPairedAngleAvg(δ:ActualPairedRealPoint N)(i j:Fin N):ℝ:=(δ i+δ j)/2

def actualPairedEqualLinear(k:ℕ)(δ:ActualPairedRealPoint N)(i:Fin N):ℝ:=
  (N:ℝ)-2*(i.val:ℝ)-1-(k:ℝ)*δ i/(2*Real.pi)

def actualEqualPairedEnergy(k:ℕ)(x δ:ActualPairedRealPoint N):ℝ:=
  (∑i:Fin N,∑j:Fin N,actualPrincipalJointPairPotential actualEqualPrincipalAngles
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j))+
    ∑i:Fin N,actualPairedEqualLinear k δ i*x i

def actualPairedAllowed(N:ℕ):Set (ActualPairedRealPoint N):=
  {δ|∀i,δ i∈actualPrincipalAllowedAngles actualEqualPrincipalAngles}

theorem actual_paired_angle_allowed_avg(δ:ActualPairedRealPoint N)(H:δ∈actualPairedAllowed N)(i j:Fin N):
    actualPairedAngleAvg δ i j∈actualPrincipalAllowedAngles actualEqualPrincipalAngles:=by
  have A:=H i
  have B:=H j
  rw [actual_equal_principal_allowed] at A B ⊢
  unfold actualPairedAngleAvg
  exact ⟨by linarith [A.1,B.1],by linarith [A.2,B.2]⟩

theorem actual_paired_allowed_convex(N:ℕ):Convex ℝ (actualPairedAllowed N):=by
  intro x X y Y a b ha hb hab i
  have A:=X i
  have B:=Y i
  rw [actual_equal_principal_allowed] at A B
  have E:= (convex_Ioo (-(Real.pi/2)) (Real.pi/2)) A B ha hb hab
  simpa only [actual_equal_principal_allowed,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using E

theorem actual_paired_radial_diff_combo(x y:ActualPairedRealPoint N)(a b:ℝ)(i j:Fin N):
    actualPairedRadialDiff (a • x+b • y) i j=a*actualPairedRadialDiff x i j+b*actualPairedRadialDiff y i j:=by
  unfold actualPairedRadialDiff
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem actual_paired_angle_avg_combo(x y:ActualPairedRealPoint N)(a b:ℝ)(i j:Fin N):
    actualPairedAngleAvg (a • x+b • y) i j=a*actualPairedAngleAvg x i j+b*actualPairedAngleAvg y i j:=by
  unfold actualPairedAngleAvg
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem actual_paired_equal_linear_combo(k:ℕ)(δ γ:ActualPairedRealPoint N)(a b:ℝ)(h:a+b=1)(i:Fin N):
    actualPairedEqualLinear k (a • δ+b • γ) i=a*actualPairedEqualLinear k δ i+b*actualPairedEqualLinear k γ i:=by
  unfold actualPairedEqualLinear
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show b=1-a by linarith]
  ring

theorem actual_equal_paired_energy_radial_convex(k:ℕ)(δ:ActualPairedRealPoint N)(A:δ∈actualPairedAllowed N):
    ConvexOn ℝ univ (fun x=>actualEqualPairedEnergy k x δ):=by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have E(i j:Fin N):actualPrincipalJointPairPotential actualEqualPrincipalAngles
      (actualPairedRadialDiff (a • x+b • y) i j) (actualPairedAngleAvg δ i j)≤
      a*actualPrincipalJointPairPotential actualEqualPrincipalAngles (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)+
      b*actualPrincipalJointPairPotential actualEqualPrincipalAngles (actualPairedRadialDiff y i j) (actualPairedAngleAvg δ i j):=by
    rw [actual_paired_radial_diff_combo]
    exact (actual_principal_joint_pair_radial_convex _ _ (actual_paired_angle_allowed_avg δ A i j)).2
      (mem_univ (actualPairedRadialDiff x i j)) (mem_univ (actualPairedRadialDiff y i j)) ha hb hab
  have R(i:Fin N):actualPairedEqualLinear k δ i*(a • x+b • y) i=
      a*(actualPairedEqualLinear k δ i*x i)+b*(actualPairedEqualLinear k δ i*y i):=by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  have L:=Finset.sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset (Fin N)))=>
    Finset.sum_le_sum (s:=univ) (fun j (_:j∈(univ:Finset (Fin N)))=>E i j))
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at L
  unfold actualEqualPairedEnergy
  simp_rw [R,Finset.sum_add_distrib,←Finset.mul_sum,smul_eq_mul,mul_add]
  linarith

theorem actual_equal_paired_energy_angle_concave(k:ℕ)(x:ActualPairedRealPoint N):
    ConcaveOn ℝ (actualPairedAllowed N) (actualEqualPairedEnergy k x):=by
  refine ⟨actual_paired_allowed_convex N,?_⟩
  intro δ D γ G a b ha hb hab
  have Z:(0:ℝ)∈actualPrincipalAllowedAngles actualEqualPrincipalAngles:=by
    rw [actual_equal_principal_allowed];exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have E(i j:Fin N):a*actualPrincipalJointPairPotential actualEqualPrincipalAngles
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)+
      b*actualPrincipalJointPairPotential actualEqualPrincipalAngles
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg γ i j)≤
      actualPrincipalJointPairPotential actualEqualPrincipalAngles (actualPairedRadialDiff x i j)
        (actualPairedAngleAvg (a • δ+b • γ) i j):=by
    rw [actual_paired_angle_avg_combo]
    exact (actual_principal_joint_pair_angle_concave _ _ Z).2
      (actual_paired_angle_allowed_avg δ D i j) (actual_paired_angle_allowed_avg γ G i j) ha hb hab
  have R(i:Fin N):actualPairedEqualLinear k (a • δ+b • γ) i*x i=
      a*(actualPairedEqualLinear k δ i*x i)+b*(actualPairedEqualLinear k γ i*x i):=by rw [actual_paired_equal_linear_combo k δ γ a b hab];ring
  have L:=Finset.sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset (Fin N)))=>
    Finset.sum_le_sum (s:=univ) (fun j (_:j∈(univ:Finset (Fin N)))=>E i j))
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at L
  unfold actualEqualPairedEnergy
  simp_rw [R,Finset.sum_add_distrib,←Finset.mul_sum,smul_eq_mul,mul_add]
  linarith

theorem actual_equal_paired_energy_radial_continuous(k:ℕ)(δ:ActualPairedRealPoint N)(A:δ∈actualPairedAllowed N):
    Continuous (fun x=>actualEqualPairedEnergy k x δ):=by
  have P(i j:Fin N):Continuous (fun x:ActualPairedRealPoint N=>actualPrincipalJointPairPotential actualEqualPrincipalAngles
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)):=by
    have C:Continuous (fun t=>actualPrincipalJointPairPotential actualEqualPrincipalAngles t (actualPairedAngleAvg δ i j)):=
      continuous_iff_continuousAt.mpr fun t=>(actual_principal_joint_pair_radial_deriv _ _ t
        (actual_paired_angle_allowed_avg δ A i j)).continuousAt
    exact C.comp ((continuous_apply j).sub (continuous_apply i))
  have Q:Continuous (fun x:ActualPairedRealPoint N=>∑i:Fin N,actualPairedEqualLinear k δ i*x i):=by
    exact continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_apply i))
  exact (continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>P i j))).add Q

theorem actual_equal_paired_energy_angle_continuous(k:ℕ)(x:ActualPairedRealPoint N):
    ContinuousOn (actualEqualPairedEnergy k x) (actualPairedAllowed N):=by
  have Z:(0:ℝ)∈actualPrincipalAllowedAngles actualEqualPrincipalAngles:=by
    rw [actual_equal_principal_allowed];exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have P(i j:Fin N):ContinuousOn (fun δ:ActualPairedRealPoint N=>actualPrincipalJointPairPotential actualEqualPrincipalAngles
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)) (actualPairedAllowed N):=by
    let f:=actualPrincipalJointPairPotential actualEqualPrincipalAngles (actualPairedRadialDiff x i j)
    have C:ContinuousOn f (actualPrincipalAllowedAngles actualEqualPrincipalAngles):=
      fun u U=>(actual_principal_joint_pair_angle_deriv _ _ u Z U).continuousAt.continuousWithinAt
    have D:Continuous (fun δ:ActualPairedRealPoint N=>actualPairedAngleAvg δ i j):=by unfold actualPairedAngleAvg;fun_prop
    exact C.comp D.continuousOn (fun δ A=>actual_paired_angle_allowed_avg δ A i j)
  have Q:Continuous (fun δ:ActualPairedRealPoint N=>∑i:Fin N,actualPairedEqualLinear k δ i*x i):=by
    apply continuous_finsetSum
    intro i _
    unfold actualPairedEqualLinear
    fun_prop
  exact (continuousOn_finsetSum _ (fun i _=>continuousOn_finsetSum _ (fun j _=>P i j))).add Q.continuousOn

theorem actual_equal_paired_energy_zero_radial(k:ℕ)(δ:ActualPairedRealPoint N)(A:δ∈actualPairedAllowed N):
    actualEqualPairedEnergy k 0 δ≤0:=by
  unfold actualEqualPairedEnergy
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,actualPairedRadialDiff,sub_self]
  apply Finset.sum_nonpos
  intro i _
  apply Finset.sum_nonpos
  intro j _
  let α:=actualPairedAngleAvg δ i j
  have H:α∈actualPrincipalAllowedAngles actualEqualPrincipalAngles:=actual_paired_angle_allowed_avg δ A i j
  have P: (∫u in (0:ℝ)..α,actualPrincipalRealMatter actualEqualPrincipalAngles 0 u)≥0:=by
    by_cases T:0≤α
    · apply intervalIntegral.integral_nonneg T
      intro u U
      have S: u∈actualPrincipalAllowedAngles actualEqualPrincipalAngles:=by
        rw [actual_equal_principal_allowed] at H ⊢
        exact ⟨by linarith [U.1,Real.pi_pos],U.2.trans_lt H.2⟩
      exact actual_equal_angle_real_nonnegative 0 u S U.1
    · rw [intervalIntegral.integral_symm]
      rw [←intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg (le_of_not_ge T)
      intro u U
      have S: u∈actualPrincipalAllowedAngles actualEqualPrincipalAngles:=by
        rw [actual_equal_principal_allowed] at H ⊢
        exact ⟨H.1.trans_le U.1,by linarith [U.2,Real.pi_pos]⟩
      have Z:(0:ℝ)∈actualPrincipalAllowedAngles actualEqualPrincipalAngles:=by
        rw [actual_equal_principal_allowed];exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
      have E:=(actual_principal_real_matter_angle_strict actualEqualPrincipalAngles 0).monotoneOn S Z U.2
      rw [actual_equal_angle_real_zero] at E
      exact neg_nonneg.mpr E
  change actualPrincipalJointPairPotential actualEqualPrincipalAngles 0 α≤0
  unfold actualPrincipalJointPairPotential actualFixedAngleRadialPrimitive
  rw [intervalIntegral.integral_same,zero_sub]
  exact neg_nonpos.mpr (div_nonneg P (by positivity))

#print axioms actual_equal_paired_energy_radial_convex
#print axioms actual_equal_paired_energy_angle_concave
#print axioms actual_equal_paired_energy_zero_radial
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
