import AdS4CFT3.TwistedABJMActualSplitPairedEnergy
import AdS4CFT3.TwistedABJMActualSplitNaturalSelfWall
import AdS4CFT3.TwistedABJMActualEqualPairedSaddleDerivative
/-! # True split paired phase and real row derivatives
Radial reciprocity holds throughout the true asymmetric strip even though
odd angular symmetry fails. The exact paired energy derivative in the
angle direction is minus the genuine physical real row, and its radial
derivative includes the original split CS phase and integer labels.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {N:ℕ}

def actualSplitPairedW(A B:ℝ)(x δ:ActualPairedRealPoint N)(i j:Fin N):ℝ:=
  actualSplitNaturalOccupancy A B (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j)

def actualSplitPairedR(A B:ℝ)(x δ:ActualPairedRealPoint N)(i j:Fin N):ℝ:=
  actualSplitRealMatter A B (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)

def actualSplitPairedPhaseGradient(k:ℕ)(A B c:ℝ)(x δ:ActualPairedRealPoint N)(i:Fin N):ℝ:=
  (N:ℝ)-2*(∑j:Fin N,actualSplitPairedW A B x δ i j)+actualPairedSplitLinear k c δ i

def actualSplitPairedRealRow(k:ℕ)(A B:ℝ)(x δ:ActualPairedRealPoint N)(i:Fin N):ℝ:=
  (k:ℝ)*x i+∑j:Fin N,actualSplitPairedR A B x δ i j

def actualSplitPairedAngleGradient(k:ℕ)(A B:ℝ)(x δ:ActualPairedRealPoint N)(i:Fin N):ℝ:=
  -actualSplitPairedRealRow k A B x δ i/(2*Real.pi)

theorem actual_split_paired_W_reciprocal(A B:ℝ)(Par:actualSplitNaturalParameters A B)(x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)(i j:Fin N):
    actualSplitPairedW A B x δ j i=1-actualSplitPairedW A B x δ i j:=by
  have H:= (actual_split_natural_matter_radial_symmetry A B Par (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)
    (actual_split_paired_angle_allowed_avg A B δ OK i j)).1
  unfold actualSplitPairedW
  rw [show actualPairedRadialDiff x j i= -actualPairedRadialDiff x i j by unfold actualPairedRadialDiff;ring,
    show actualPairedAngleAvg δ j i=actualPairedAngleAvg δ i j by unfold actualPairedAngleAvg;ring]
  exact H

theorem actual_split_paired_R_symmetric(A B:ℝ)(Par:actualSplitNaturalParameters A B)(x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)(i j:Fin N):
    actualSplitPairedR A B x δ j i=actualSplitPairedR A B x δ i j:=by
  have H:= (actual_split_natural_matter_radial_symmetry A B Par (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j)
    (actual_split_paired_angle_allowed_avg A B δ OK i j)).2
  unfold actualSplitPairedR
  rw [show actualPairedRadialDiff x j i= -actualPairedRadialDiff x i j by unfold actualPairedRadialDiff;ring,
    show actualPairedAngleAvg δ j i=actualPairedAngleAvg δ i j by unfold actualPairedAngleAvg;ring]
  exact H

theorem actual_split_paired_radial_gradient_combine(k:ℕ)(A B c:ℝ)(Par:actualSplitNaturalParameters A B)(x δ d:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B):
    (∑i:Fin N,∑j:Fin N,actualSplitPairedW A B x δ i j*actualPairedRadialDiff d i j)+
      (∑i:Fin N,actualPairedSplitLinear k c δ i*d i)=∑i:Fin N,actualSplitPairedPhaseGradient k A B c x δ i*d i:=by
  have C (i:Fin N):∑j:Fin N,actualSplitPairedW A B x δ j i=(N:ℝ)-∑j:Fin N,actualSplitPairedW A B x δ i j:=by
    simp_rw [actual_split_paired_W_reciprocal A B Par x δ OK i,Finset.sum_sub_distrib]
    simp
  unfold actualPairedRadialDiff
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  have U:(∑i:Fin N,∑j:Fin N,actualSplitPairedW A B x δ i j*d j)=
      ∑j:Fin N,((N:ℝ)-∑i:Fin N,actualSplitPairedW A B x δ j i)*d j:=by
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,C]
  rw [U]
  simp_rw [←Finset.sum_mul]
  have E(i:Fin N):actualSplitPairedPhaseGradient k A B c x δ i*d i=
      ((N:ℝ)-∑j:Fin N,actualSplitPairedW A B x δ i j)*d i-
      (∑j:Fin N,actualSplitPairedW A B x δ i j)*d i+actualPairedSplitLinear k c δ i*d i:=by
    unfold actualSplitPairedPhaseGradient
    ring
  simp_rw [E,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem actual_split_paired_angle_gradient_combine(k:ℕ)(A B c:ℝ)(Par:actualSplitNaturalParameters A B)(x δ d:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B):
    (∑i:Fin N,∑j:Fin N,(-actualSplitPairedR A B x δ i j/(2*Real.pi))*actualPairedAngleAvg d i j)+
      (∑i:Fin N,-(k:ℝ)*d i/(2*Real.pi)*x i)=∑i:Fin N,actualSplitPairedAngleGradient k A B x δ i*d i:=by
  let r(i j:Fin N):ℝ:= -actualSplitPairedR A B x δ i j/(2*Real.pi)
  have Sym(i j:Fin N):r j i=r i j:=by unfold r;rw [actual_split_paired_R_symmetric A B Par x δ OK i j]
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
  have L:(∑j:Fin N,r i j)= -(∑j:Fin N,actualSplitPairedR A B x δ i j)/(2*Real.pi):=by
    unfold r
    rw [←Finset.sum_div,Finset.sum_neg_distrib]
  rw [L]
  unfold actualSplitPairedAngleGradient actualSplitPairedRealRow
  ring

attribute [local irreducible] actualSplitJointPairPotential in
set_option maxHeartbeats 600000 in
theorem actual_split_paired_energy_radial_direction_deriv(k:ℕ)(A B c:ℝ)(Par:actualSplitNaturalParameters A B)(x δ d:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N A B):
    HasDerivAt (fun t:ℝ=>actualSplitPairedEnergy k A B c (actualPairedLine x d t) δ)
      (∑i:Fin N,actualSplitPairedPhaseGradient k A B c x δ i*d i) 0:=by
  have P(i j:Fin N):HasDerivAt
      (fun t:ℝ=>actualSplitJointPairPotential A B
        (actualPairedRadialDiff (actualPairedLine x d t) i j) (actualPairedAngleAvg δ i j))
      (actualSplitPairedW A B x δ i j*actualPairedRadialDiff d i j) 0:=by
    let g(t:ℝ):ℝ:=actualPairedRadialDiff (actualPairedLine x d t) i j
    let F(t:ℝ):ℝ:=actualSplitJointPairPotential A B t (actualPairedAngleAvg δ i j)
    have G:HasDerivAt g (actualPairedRadialDiff d i j) 0:=by
      have D:=((hasDerivAt_id' (0:ℝ)).mul_const (actualPairedRadialDiff d i j)).const_add (actualPairedRadialDiff x i j)
      convert D using 1 <;>try (solve | ring)
      all_goals (funext t;unfold g actualPairedRadialDiff actualPairedLine;ring)
    have H:HasDerivAt F (actualSplitPairedW A B x δ i j) (g 0):=by
      unfold g
      rw [actual_paired_line_zero]
      exact actual_split_joint_pair_radial_deriv A B Par (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j) (actual_split_paired_angle_allowed_avg A B δ OK i j)
    exact actual_phase_radial_chain_rule F g _ _ H G
  have Sum:HasDerivAt (fun t:ℝ=>∑i:Fin N,∑j:Fin N,actualSplitJointPairPotential A B
      (actualPairedRadialDiff (actualPairedLine x d t) i j) (actualPairedAngleAvg δ i j))
      (∑i:Fin N,∑j:Fin N,actualSplitPairedW A B x δ i j*actualPairedRadialDiff d i j) 0:=
    HasDerivAt.fun_sum (fun i _=>HasDerivAt.fun_sum (fun j _=>P i j))
  have L(i:Fin N):HasDerivAt (fun t:ℝ=>actualPairedSplitLinear k c δ i*(actualPairedLine x d t i))
      (actualPairedSplitLinear k c δ i*d i) 0:=by
    have E:HasDerivAt (fun t:ℝ=> x i+t*d i) (d i) 0:=by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (x i)
    exact E.const_mul _
  have Q:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>L i)
  have E:=Sum.fun_add Q
  rw [actual_split_paired_radial_gradient_combine k A B c Par x δ d OK] at E
  exact E

attribute [local irreducible] actualSplitJointPairPotential in
set_option maxHeartbeats 600000 in
theorem actual_split_paired_energy_angle_direction_deriv(k:ℕ)(A B c:ℝ)(Par:actualSplitNaturalParameters A B)(x δ d:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N A B):
    HasDerivAt (fun t:ℝ=>actualSplitPairedEnergy k A B c x (actualPairedLine δ d t))
      (∑i:Fin N,actualSplitPairedAngleGradient k A B x δ i*d i) 0:=by
  have Z:=actual_split_natural_zero_allowed A B Par
  have P(i j:Fin N):HasDerivAt
      (fun t:ℝ=>actualSplitJointPairPotential A B
        (actualPairedRadialDiff x i j) (actualPairedAngleAvg (actualPairedLine δ d t) i j))
      ((-actualSplitPairedR A B x δ i j/(2*Real.pi))*actualPairedAngleAvg d i j) 0:=by
    let g(t:ℝ):ℝ:=actualPairedAngleAvg (actualPairedLine δ d t) i j
    let F:=actualSplitJointPairPotential A B (actualPairedRadialDiff x i j)
    have G:HasDerivAt g (actualPairedAngleAvg d i j) 0:=by
      have D:=((hasDerivAt_id' (0:ℝ)).mul_const (actualPairedAngleAvg d i j)).const_add (actualPairedAngleAvg δ i j)
      convert D using 1 <;>try (solve | ring)
      all_goals (funext t;unfold g actualPairedAngleAvg actualPairedLine;ring)
    have H:HasDerivAt F (-actualSplitPairedR A B x δ i j/(2*Real.pi)) (g 0):=by
      unfold g
      rw [actual_paired_line_zero]
      exact actual_split_joint_pair_angle_deriv A B Par (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j) Z (actual_split_paired_angle_allowed_avg A B δ OK i j)
    exact actual_phase_radial_chain_rule F g _ _ H G
  have Sum:HasDerivAt (fun t:ℝ=>∑i:Fin N,∑j:Fin N,actualSplitJointPairPotential A B
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg (actualPairedLine δ d t) i j))
      (∑i:Fin N,∑j:Fin N,(-actualSplitPairedR A B x δ i j/(2*Real.pi))*actualPairedAngleAvg d i j) 0:=
    HasDerivAt.fun_sum (fun i _=>HasDerivAt.fun_sum (fun j _=>P i j))
  have L(i:Fin N):HasDerivAt (fun t:ℝ=>actualPairedSplitLinear k c (actualPairedLine δ d t) i*x i)
      (-(k:ℝ)*d i/(2*Real.pi)*x i) 0:=by
    have E:HasDerivAt (fun t:ℝ=>actualPairedSplitLinear k c δ i+t*(-(k:ℝ)*d i/(2*Real.pi))) (-(k:ℝ)*d i/(2*Real.pi)) 0:=by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (-(k:ℝ)*d i/(2*Real.pi))).const_add (actualPairedSplitLinear k c δ i)
    convert E.mul_const (x i) using 1
    funext t
    unfold actualPairedSplitLinear actualPairedLine
    ring
  have Q:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>L i)
  have E:=Sum.fun_add Q
  rw [actual_split_paired_angle_gradient_combine k A B c Par x δ d OK] at E
  exact E

#print axioms actual_split_paired_energy_radial_direction_deriv
#print axioms actual_split_paired_energy_angle_direction_deriv
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
