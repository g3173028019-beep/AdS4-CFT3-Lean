import AdS4CFT3.TwistedABJMActualEqualAnglePairedEnergy
import AdS4CFT3.TwistedABJMActualPrincipalFixedAngleRadialDirectionDerivative
/-! # True equal-angle paired energy gradients

The radial gradient is the exact imaginary row residual divided
by π in the paired labels; the angular gradient is the negative
of the true real row divided by 2π. The two actual node rows
combine through the exact reciprocal/real-even pair symmetry,
not a presumed symmetric Hessian. Directional derivatives here
are actual differentiable finite sums of the original pair
potential and physical CS/label linear term.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {N:ℕ}

def actualEqualPairedW(x δ:ActualPairedRealPoint N)(i j:Fin N):ℝ:=
  actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j)

def actualEqualPairedR(x δ:ActualPairedRealPoint N)(i j:Fin N):ℝ:=
  actualPrincipalRealMatter actualEqualPrincipalAngles (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)

def actualEqualPairedPhaseGradient(k:ℕ)(x δ:ActualPairedRealPoint N)(i:Fin N):ℝ:=
  (N:ℝ)-2*(∑j:Fin N,actualEqualPairedW x δ i j)+actualPairedEqualLinear k δ i

def actualEqualPairedRealRow(k:ℕ)(x δ:ActualPairedRealPoint N)(i:Fin N):ℝ:=
  (k:ℝ)*x i+∑j:Fin N,actualEqualPairedR x δ i j

def actualEqualPairedAngleGradient(k:ℕ)(x δ:ActualPairedRealPoint N)(i:Fin N):ℝ:=
  -actualEqualPairedRealRow k x δ i/(2*Real.pi)

def actualPairedLine(x d:ActualPairedRealPoint N)(t:ℝ):ActualPairedRealPoint N:=fun i=>x i+t*d i

theorem actual_paired_line_zero(x d:ActualPairedRealPoint N):actualPairedLine x d 0=x:=by funext i;simp [actualPairedLine]

theorem actual_paired_line_continuous(x d:ActualPairedRealPoint N):Continuous (actualPairedLine x d):=by
  apply continuous_pi
  intro i
  unfold actualPairedLine
  fun_prop

theorem actual_equal_paired_W_reciprocal(x δ:ActualPairedRealPoint N)(A:δ∈actualPairedAllowed N)(i j:Fin N):
    actualEqualPairedW x δ j i=1-actualEqualPairedW x δ i j:=by
  have H:= (actual_equal_angle_matter_radial_symmetry (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)
    (actual_paired_angle_allowed_avg δ A i j)).1
  unfold actualEqualPairedW
  rw [show actualPairedRadialDiff x j i= -actualPairedRadialDiff x i j by unfold actualPairedRadialDiff;ring,
    show actualPairedAngleAvg δ j i=actualPairedAngleAvg δ i j by unfold actualPairedAngleAvg;ring]
  exact H

theorem actual_equal_paired_R_symmetric(x δ:ActualPairedRealPoint N)(A:δ∈actualPairedAllowed N)(i j:Fin N):
    actualEqualPairedR x δ j i=actualEqualPairedR x δ i j:=by
  have H:= (actual_equal_angle_matter_radial_symmetry (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)
    (actual_paired_angle_allowed_avg δ A i j)).2
  unfold actualEqualPairedR
  rw [show actualPairedRadialDiff x j i= -actualPairedRadialDiff x i j by unfold actualPairedRadialDiff;ring,
    show actualPairedAngleAvg δ j i=actualPairedAngleAvg δ i j by unfold actualPairedAngleAvg;ring]
  exact H

theorem actual_equal_paired_radial_gradient_combine(k:ℕ)(x δ d:ActualPairedRealPoint N)(A:δ∈actualPairedAllowed N):
    (∑i:Fin N,∑j:Fin N,actualEqualPairedW x δ i j*actualPairedRadialDiff d i j)+
      (∑i:Fin N,actualPairedEqualLinear k δ i*d i)=∑i:Fin N,actualEqualPairedPhaseGradient k x δ i*d i:=by
  have C (i:Fin N):∑j:Fin N,actualEqualPairedW x δ j i=(N:ℝ)-∑j:Fin N,actualEqualPairedW x δ i j:=by
    simp_rw [actual_equal_paired_W_reciprocal x δ A i,Finset.sum_sub_distrib]
    simp
  unfold actualPairedRadialDiff
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  have U:(∑i:Fin N,∑j:Fin N,actualEqualPairedW x δ i j*d j)=
      ∑j:Fin N,((N:ℝ)-∑i:Fin N,actualEqualPairedW x δ j i)*d j:=by
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,C]
  rw [U]
  simp_rw [←Finset.sum_mul]
  have E(i:Fin N):actualEqualPairedPhaseGradient k x δ i*d i=
      ((N:ℝ)-∑j:Fin N,actualEqualPairedW x δ i j)*d i-
      (∑j:Fin N,actualEqualPairedW x δ i j)*d i+actualPairedEqualLinear k δ i*d i:=by
    unfold actualEqualPairedPhaseGradient
    ring
  simp_rw [E,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem actual_equal_paired_angle_gradient_combine(k:ℕ)(x δ d:ActualPairedRealPoint N)(A:δ∈actualPairedAllowed N):
    (∑i:Fin N,∑j:Fin N,(-actualEqualPairedR x δ i j/(2*Real.pi))*actualPairedAngleAvg d i j)+
      (∑i:Fin N,-(k:ℝ)*d i/(2*Real.pi)*x i)=∑i:Fin N,actualEqualPairedAngleGradient k x δ i*d i:=by
  let r(i j:Fin N):ℝ:= -actualEqualPairedR x δ i j/(2*Real.pi)
  have Sym(i j:Fin N):r j i=r i j:=by unfold r;rw [actual_equal_paired_R_symmetric x δ A i j]
  have H(i j:Fin N):r i j*actualPairedAngleAvg d i j=(r i j*(d i))/2+(r i j*(d j))/2:=by
    unfold actualPairedAngleAvg;ring
  change (∑i:Fin N,∑j:Fin N,r i j*actualPairedAngleAvg d i j)+
      (∑i:Fin N,-(k:ℝ)*d i/(2*Real.pi)*x i)=_
  simp_rw [H,Finset.sum_add_distrib]
  have E:(∑i:Fin N,∑j:Fin N,(r i j*d j)/2)=∑i:Fin N,∑j:Fin N,(r i j*d i)/2:=by
    rw [Finset.sum_comm]
    simp_rw [Sym]
  rw [E]
  have Q:(∑i:Fin N,∑j:Fin N,r i j*d i/2)+(∑i:Fin N,∑j:Fin N,r i j*d i/2)=
      ∑i:Fin N,∑j:Fin N,r i j*d i:=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [Q]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_mul]
  have L:(∑j:Fin N,r i j)= -(∑j:Fin N,actualEqualPairedR x δ i j)/(2*Real.pi):=by
    unfold r
    rw [←Finset.sum_div,Finset.sum_neg_distrib]
  rw [L]
  unfold actualEqualPairedAngleGradient actualEqualPairedRealRow
  ring

attribute [local irreducible] actualPrincipalJointPairPotential in
set_option maxHeartbeats 600000 in
theorem actual_equal_paired_energy_radial_direction_deriv(k:ℕ)(x δ d:ActualPairedRealPoint N)
    (A:δ∈actualPairedAllowed N):
    HasDerivAt (fun t:ℝ=>actualEqualPairedEnergy k (actualPairedLine x d t) δ)
      (∑i:Fin N,actualEqualPairedPhaseGradient k x δ i*d i) 0:=by
  have P(i j:Fin N):HasDerivAt
      (fun t:ℝ=>actualPrincipalJointPairPotential actualEqualPrincipalAngles
        (actualPairedRadialDiff (actualPairedLine x d t) i j) (actualPairedAngleAvg δ i j))
      (actualEqualPairedW x δ i j*actualPairedRadialDiff d i j) 0:=by
    let g(t:ℝ):ℝ:=actualPairedRadialDiff (actualPairedLine x d t) i j
    let F(t:ℝ):ℝ:=actualPrincipalJointPairPotential actualEqualPrincipalAngles t (actualPairedAngleAvg δ i j)
    have G:HasDerivAt g (actualPairedRadialDiff d i j) 0:=by
      have D:=((hasDerivAt_id' (0:ℝ)).mul_const (actualPairedRadialDiff d i j)).const_add (actualPairedRadialDiff x i j)
      convert D using 1 <;>try (solve | ring)
      all_goals (funext t;unfold g actualPairedRadialDiff actualPairedLine;ring)
    have H:HasDerivAt F (actualEqualPairedW x δ i j) (g 0):=by
      unfold g
      rw [actual_paired_line_zero]
      exact actual_principal_joint_pair_radial_deriv actualEqualPrincipalAngles (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j) (actual_paired_angle_allowed_avg δ A i j)
    exact actual_phase_radial_chain_rule F g _ _ H G
  have Sum:HasDerivAt (fun t:ℝ=>∑i:Fin N,∑j:Fin N,actualPrincipalJointPairPotential actualEqualPrincipalAngles
      (actualPairedRadialDiff (actualPairedLine x d t) i j) (actualPairedAngleAvg δ i j))
      (∑i:Fin N,∑j:Fin N,actualEqualPairedW x δ i j*actualPairedRadialDiff d i j) 0:=
    HasDerivAt.fun_sum (fun i _=>HasDerivAt.fun_sum (fun j _=>P i j))
  have L(i:Fin N):HasDerivAt (fun t:ℝ=>actualPairedEqualLinear k δ i*(actualPairedLine x d t i))
      (actualPairedEqualLinear k δ i*d i) 0:=by
    have E:HasDerivAt (fun t:ℝ=> x i+t*d i) (d i) 0:=by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (x i)
    exact E.const_mul _
  have Q:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>L i)
  have E:=Sum.fun_add Q
  rw [actual_equal_paired_radial_gradient_combine k x δ d A] at E
  exact E

attribute [local irreducible] actualPrincipalJointPairPotential in
set_option maxHeartbeats 600000 in
theorem actual_equal_paired_energy_angle_direction_deriv(k:ℕ)(x δ d:ActualPairedRealPoint N)
    (A:δ∈actualPairedAllowed N):
    HasDerivAt (fun t:ℝ=>actualEqualPairedEnergy k x (actualPairedLine δ d t))
      (∑i:Fin N,actualEqualPairedAngleGradient k x δ i*d i) 0:=by
  have Z:(0:ℝ)∈actualPrincipalAllowedAngles actualEqualPrincipalAngles:=by
    rw [actual_equal_principal_allowed];exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have P(i j:Fin N):HasDerivAt
      (fun t:ℝ=>actualPrincipalJointPairPotential actualEqualPrincipalAngles
        (actualPairedRadialDiff x i j) (actualPairedAngleAvg (actualPairedLine δ d t) i j))
      ((-actualEqualPairedR x δ i j/(2*Real.pi))*actualPairedAngleAvg d i j) 0:=by
    let g(t:ℝ):ℝ:=actualPairedAngleAvg (actualPairedLine δ d t) i j
    let F:=actualPrincipalJointPairPotential actualEqualPrincipalAngles (actualPairedRadialDiff x i j)
    have G:HasDerivAt g (actualPairedAngleAvg d i j) 0:=by
      have D:=((hasDerivAt_id' (0:ℝ)).mul_const (actualPairedAngleAvg d i j)).const_add (actualPairedAngleAvg δ i j)
      convert D using 1 <;>try (solve | ring)
      all_goals (funext t;unfold g actualPairedAngleAvg actualPairedLine;ring)
    have H:HasDerivAt F (-actualEqualPairedR x δ i j/(2*Real.pi)) (g 0):=by
      unfold g
      rw [actual_paired_line_zero]
      exact actual_principal_joint_pair_angle_deriv actualEqualPrincipalAngles (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j) Z (actual_paired_angle_allowed_avg δ A i j)
    exact actual_phase_radial_chain_rule F g _ _ H G
  have Sum:HasDerivAt (fun t:ℝ=>∑i:Fin N,∑j:Fin N,actualPrincipalJointPairPotential actualEqualPrincipalAngles
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg (actualPairedLine δ d t) i j))
      (∑i:Fin N,∑j:Fin N,(-actualEqualPairedR x δ i j/(2*Real.pi))*actualPairedAngleAvg d i j) 0:=
    HasDerivAt.fun_sum (fun i _=>HasDerivAt.fun_sum (fun j _=>P i j))
  have L(i:Fin N):HasDerivAt (fun t:ℝ=>actualPairedEqualLinear k (actualPairedLine δ d t) i*x i)
      (-(k:ℝ)*d i/(2*Real.pi)*x i) 0:=by
    have E:HasDerivAt (fun t:ℝ=>actualPairedEqualLinear k δ i+t*(-(k:ℝ)*d i/(2*Real.pi))) (-(k:ℝ)*d i/(2*Real.pi)) 0:=by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (-(k:ℝ)*d i/(2*Real.pi))).const_add (actualPairedEqualLinear k δ i)
    convert E.mul_const (x i) using 1
    funext t
    unfold actualPairedEqualLinear actualPairedLine
    ring
  have Q:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>L i)
  have E:=Sum.fun_add Q
  rw [actual_equal_paired_angle_gradient_combine k x δ d A] at E
  exact E

#print axioms actual_equal_paired_energy_radial_direction_deriv
#print axioms actual_equal_paired_energy_angle_direction_deriv
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
