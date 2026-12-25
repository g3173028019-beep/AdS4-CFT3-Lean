import AdS4CFT3.TwistedABJMActualEqualPairedSaddleDerivative
import AdS4CFT3.TwistedABJMActualEqualPairedSaddleCoercivity
/-! # Mirror-odd true saddle gradients and admissible inward directions

Odd mirrored radial and angular profiles imply both genuine
physical paired gradients are odd under color reversal, by the
actual reciprocal and conjugate matter phase identities. Therefore
variations in an odd direction supported at a color and its mirror
detect exactly twice the corresponding true gradient. A fixed
mirror color has zero gradient automatically. These are actual
directions in the finite physical paired variational problem.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {N:ℕ}

theorem actual_paired_odd_diff(x:ActualPairedRealPoint N)(X:actualPairedOdd x)(i j:Fin N):
    actualPairedRadialDiff x i.rev j.rev= -actualPairedRadialDiff x i j:=by
  unfold actualPairedRadialDiff
  rw [X i,X j]
  ring

theorem actual_paired_odd_avg(δ:ActualPairedRealPoint N)(D:actualPairedOdd δ)(i j:Fin N):
    actualPairedAngleAvg δ i.rev j.rev= -actualPairedAngleAvg δ i j:=by
  unfold actualPairedAngleAvg
  rw [D i,D j]
  ring

theorem actual_equal_paired_W_mirror(x δ:ActualPairedRealPoint N)(X:actualPairedOdd x)(D:actualPairedOdd δ)
    (A:δ∈actualPairedAllowed N)(i j:Fin N):
    actualEqualPairedW x δ i.rev j.rev=1-actualEqualPairedW x δ i j:=by
  have S:=actual_paired_angle_allowed_avg δ A i j
  have E:=(actual_equal_angle_matter_sign_symmetry (-actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j) S).1
  have F:=(actual_equal_angle_matter_radial_symmetry (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j) S).1
  unfold actualEqualPairedW
  rw [actual_paired_odd_diff x X i j,actual_paired_odd_avg δ D i j,E,F]

theorem actual_equal_paired_R_mirror(x δ:ActualPairedRealPoint N)(X:actualPairedOdd x)(D:actualPairedOdd δ)
    (A:δ∈actualPairedAllowed N)(i j:Fin N):
    actualEqualPairedR x δ i.rev j.rev= -actualEqualPairedR x δ i j:=by
  have S:=actual_paired_angle_allowed_avg δ A i j
  have E:=(actual_equal_angle_matter_sign_symmetry (-actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j) S).2
  have F:=(actual_equal_angle_matter_radial_symmetry (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j) S).2
  unfold actualEqualPairedR
  rw [actual_paired_odd_diff x X i j,actual_paired_odd_avg δ D i j,E,F]

theorem actual_equal_paired_phase_gradient_odd(k:ℕ)(x δ:ActualPairedRealPoint N)
    (X:actualPairedOdd x)(D:actualPairedOdd δ)(A:δ∈actualPairedAllowed N):
    actualPairedOdd (actualEqualPairedPhaseGradient k x δ):=by
  intro i
  have E:(∑j:Fin N,actualEqualPairedW x δ i.rev j)=(N:ℝ)-∑j:Fin N,actualEqualPairedW x δ i j:=by
    calc
      _=∑j:Fin N,actualEqualPairedW x δ i.rev j.rev:=(Equiv.sum_comp Fin.revPerm (fun j=>actualEqualPairedW x δ i.rev j)).symm
      _=∑j:Fin N,(1-actualEqualPairedW x δ i j):=sum_congr rfl (fun j _=>actual_equal_paired_W_mirror x δ X D A i j)
      _=_:=by simp [Finset.sum_sub_distrib]
  have F:actualPairedEqualLinear k δ i.rev= -actualPairedEqualLinear k δ i:=by
    unfold actualPairedEqualLinear
    rw [actual_paired_rev_val_real,D i]
    ring
  unfold actualEqualPairedPhaseGradient
  rw [E,F]
  ring

theorem actual_equal_paired_real_row_odd(k:ℕ)(x δ:ActualPairedRealPoint N)
    (X:actualPairedOdd x)(D:actualPairedOdd δ)(A:δ∈actualPairedAllowed N):
    actualPairedOdd (actualEqualPairedRealRow k x δ):=by
  intro i
  have E:(∑j:Fin N,actualEqualPairedR x δ i.rev j)= -(∑j:Fin N,actualEqualPairedR x δ i j):=by
    calc
      _=∑j:Fin N,actualEqualPairedR x δ i.rev j.rev:=(Equiv.sum_comp Fin.revPerm (fun j=>actualEqualPairedR x δ i.rev j)).symm
      _=∑j:Fin N,-actualEqualPairedR x δ i j:=sum_congr rfl (fun j _=>actual_equal_paired_R_mirror x δ X D A i j)
      _=_:=sum_neg_distrib _
  unfold actualEqualPairedRealRow
  rw [X i,E]
  ring

theorem actual_equal_paired_angle_gradient_odd(k:ℕ)(x δ:ActualPairedRealPoint N)
    (X:actualPairedOdd x)(D:actualPairedOdd δ)(A:δ∈actualPairedAllowed N):
    actualPairedOdd (actualEqualPairedAngleGradient k x δ):=by
  intro i
  unfold actualEqualPairedAngleGradient
  rw [actual_equal_paired_real_row_odd k x δ X D A i]
  ring

def actualPairedMirrorDirection(i:Fin N):ActualPairedRealPoint N:=
  fun j=>(if j=i then 1 else 0)-(if j=i.rev then 1 else 0)

theorem actual_paired_mirror_direction_odd(i:Fin N):actualPairedOdd (actualPairedMirrorDirection i):=by
  intro j
  unfold actualPairedMirrorDirection
  simp only [Fin.rev_eq_iff,Fin.rev_rev]
  ring

theorem actual_paired_odd_direction_pairing(g:ActualPairedRealPoint N)(G:actualPairedOdd g)(i:Fin N):
    (∑j:Fin N,g j*actualPairedMirrorDirection i j)=2*g i:=by
  unfold actualPairedMirrorDirection
  simp_rw [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [G i]
  ring

theorem actual_paired_odd_neg(d:ActualPairedRealPoint N)(D:actualPairedOdd d):actualPairedOdd (-d):=by
  intro i
  change -(d i.rev)= -(-d i)
  rw [D i]

theorem actual_paired_line_odd(x d:ActualPairedRealPoint N)(X:actualPairedOdd x)(D:actualPairedOdd d)(t:ℝ):
    actualPairedOdd (actualPairedLine x d t):=by
  intro i
  unfold actualPairedLine
  rw [X i,D i]
  ring

theorem actual_paired_mirror_inward_box(δ:ActualPairedRealPoint N)(D:actualPairedOdd δ)(A:ℝ)(A0:0<A)
    (H:‖δ‖≤A)(i:Fin N)(I:δ i=A){t:ℝ}(T:0≤t∧t≤A):
    ‖actualPairedLine δ (-actualPairedMirrorDirection i) t‖≤A:=by
  have ne:i≠i.rev:=by intro E;have V:=D i;rw [←E,I] at V;linarith
  have K:δ i.rev= -A:=by rw [D i,I]
  apply (pi_norm_le_iff_of_nonneg A0.le).mpr
  intro j
  rw [Real.norm_eq_abs]
  unfold actualPairedLine actualPairedMirrorDirection
  simp only [Pi.neg_apply]
  by_cases J:j=i
  · subst j
    simp [ne,I]
    exact abs_le.mpr ⟨by linarith [T.1,T.2],by linarith [T.1]⟩
  · by_cases V:j=i.rev
    · subst j
      have Rev:i.rev≠i:=Ne.symm ne
      simp [Rev,K]
      exact abs_le.mpr ⟨by linarith [T.1],by linarith [T.1,T.2]⟩
    · simp [J,V]
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm δ j).trans H

#print axioms actual_equal_paired_phase_gradient_odd
#print axioms actual_equal_paired_angle_gradient_odd
#print axioms actual_paired_mirror_inward_box
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
