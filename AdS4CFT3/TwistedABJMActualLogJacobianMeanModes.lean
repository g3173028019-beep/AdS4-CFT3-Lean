import AdS4CFT3.TwistedABJMActualOffShellLogJacobian
/-! # Exact common and relative mean modes of the true original log Jacobian

The original two-node ABJM log-Jacobian has a universal right common
shift eigenvector with eigenvalue k. The sum of its upper rows minus
lower rows cancels every actual matter edge and gives k times the
relative Cartan sum. These two exact algebraic directions hold at
all root configurations, not only solved vacua or a continuum ansatz.

For positive rank and level, every differential solution has the
relative mean fixed exactly by the source relative mean divided by k.
The transverse centered component satisfies an explicitly projected
equation. The remaining inverse problem is entirely in the physical
zero-mean node fluctuations, with common and relative directions
handled algebraically. No uniform inverse bound is claimed.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N:ℕ}

def actualLowerLogMean(w:CoeffPoint N):ℂ:=(∑i:Fin N,w (.inl i))/N
def actualUpperLogMean(w:CoeffPoint N):ℂ:=(∑j:Fin N,w (.inr j))/N
def actualRelativeLogMean(w:CoeffPoint N):ℂ:=actualUpperLogMean w-actualLowerLogMean w
def actualCommonLogVector(c:ℂ):CoeffPoint N:=fun _=>c
def actualRelativeLogVector(d:ℂ):CoeffPoint N:=Sum.elim (fun _=>0) (fun _=>d)
def actualCenteredLogVector(w:CoeffPoint N):CoeffPoint N:=
  Sum.elim (fun i=>w (.inl i)-actualLowerLogMean w) (fun j=>w (.inr j)-actualUpperLogMean w)

def actualLogJacobianAction(k:ℂ)(Y:Flavors)(z w:CoeffPoint N):CoeffPoint N:=
  (originalLogJacobian k Y (lowerTuple z) (upperTuple z)).mulVec w

theorem actual_log_jacobian_common_mode(k:ℕ)(Y:Flavors)(z:CoeffPoint N)(c:ℂ):
    actualLogJacobianAction k Y z (actualCommonLogVector c)=actualCommonLogVector ((k:ℂ)*c):=by
  funext u
  unfold actualLogJacobianAction
  cases u with
  | inl i=>rw [original_lower_log_action];simp [actualCommonLogVector]
  | inr j=>rw [original_upper_log_action];simp [actualCommonLogVector]

theorem actual_log_jacobian_relative_sum(k:ℕ)(Y:Flavors)(z w:CoeffPoint N):
    (∑j:Fin N,actualLogJacobianAction k Y z w (.inr j))-
      (∑i:Fin N,actualLogJacobianAction k Y z w (.inl i))=
      (k:ℂ)*((∑j:Fin N,w (.inr j))-(∑i:Fin N,w (.inl i))):=by
  unfold actualLogJacobianAction
  simp_rw [original_lower_log_action,original_upper_log_action,sum_add_distrib,←mul_sum]
  rw [sum_comm (f:=fun j i=>tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)))]
  ring

theorem actual_log_jacobian_relative_mean(k:ℕ)(Y:Flavors)(z w:CoeffPoint N):
    actualRelativeLogMean (actualLogJacobianAction k Y z w)=(k:ℂ)*actualRelativeLogMean w:=by
  unfold actualRelativeLogMean actualUpperLogMean actualLowerLogMean
  rw [←sub_div,actual_log_jacobian_relative_sum]
  ring

theorem actual_log_vector_mean_decomposition(w:CoeffPoint N):
    w=actualCommonLogVector (actualLowerLogMean w)+actualRelativeLogVector (actualRelativeLogMean w)+actualCenteredLogVector w:=by
  funext u
  cases u <;> simp [actualCommonLogVector,actualRelativeLogVector,actualCenteredLogVector,actualRelativeLogMean] <;> ring

theorem actual_centered_log_vector_lower_mean(hN:0<N)(w:CoeffPoint N):
    actualLowerLogMean (actualCenteredLogVector w)=0:=by
  simp only [actualLowerLogMean,actualCenteredLogVector,Sum.elim_inl]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have Nn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  field_simp [Nn] <;> ring

theorem actual_centered_log_vector_upper_mean(hN:0<N)(w:CoeffPoint N):
    actualUpperLogMean (actualCenteredLogVector w)=0:=by
  simp only [actualUpperLogMean,actualCenteredLogVector,Sum.elim_inr]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have Nn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  field_simp [Nn] <;> ring

theorem actual_centered_log_vector_add(w v:CoeffPoint N):
    actualCenteredLogVector (w+v)=actualCenteredLogVector w+actualCenteredLogVector v:=by
  have L:actualLowerLogMean (w+v)=actualLowerLogMean w+actualLowerLogMean v:=by
    unfold actualLowerLogMean
    simp only [Pi.add_apply,sum_add_distrib,add_div]
  have U:actualUpperLogMean (w+v)=actualUpperLogMean w+actualUpperLogMean v:=by
    unfold actualUpperLogMean
    simp only [Pi.add_apply,sum_add_distrib,add_div]
  funext u
  cases u with
  | inl i=>
    change w (.inl i)+v (.inl i)-actualLowerLogMean (w+v)=
      w (.inl i)-actualLowerLogMean w+(v (.inl i)-actualLowerLogMean v)
    rw [L];ring
  | inr j=>
    change w (.inr j)+v (.inr j)-actualUpperLogMean (w+v)=
      w (.inr j)-actualUpperLogMean w+(v (.inr j)-actualUpperLogMean v)
    rw [U];ring

theorem actual_centered_common_mode_zero(hN:0<N)(c:ℂ):
    actualCenteredLogVector (actualCommonLogVector (N:=N) c)=0:=by
  have Nn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  have L:actualLowerLogMean (actualCommonLogVector (N:=N) c)=c:=by
    simp [actualLowerLogMean,actualCommonLogVector,Finset.sum_const,nsmul_eq_mul,mul_comm c, Nn]
  have U:actualUpperLogMean (actualCommonLogVector (N:=N) c)=c:=by
    simp [actualUpperLogMean,actualCommonLogVector,Finset.sum_const,nsmul_eq_mul,mul_comm c,Nn]
  funext u
  cases u <;> simp [actualCenteredLogVector,actualCommonLogVector,L,U]

theorem actual_log_jacobian_action_add(k:ℂ)(Y:Flavors)(z w v:CoeffPoint N):
    actualLogJacobianAction k Y z (w+v)=actualLogJacobianAction k Y z w+actualLogJacobianAction k Y z v:=
  Matrix.mulVec_add _ _ _

theorem actual_log_jacobian_differential_mean_elimination {k:ℕ}(hN:0<N)(hk:0<k)
    (Y:Flavors)(z w b:CoeffPoint N)(E:actualLogJacobianAction k Y z w=b):
    actualRelativeLogMean w=actualRelativeLogMean b/k∧
    actualCenteredLogVector (actualLogJacobianAction k Y z (actualCenteredLogVector w))=
      actualCenteredLogVector b-
        actualCenteredLogVector (actualLogJacobianAction k Y z
          (actualRelativeLogVector (actualRelativeLogMean b/k))):=by
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have F:=actual_log_jacobian_relative_mean k Y z w
  rw [E] at F
  have R:actualRelativeLogMean w=actualRelativeLogMean b/k:=by field_simp [kn];linear_combination -F
  refine ⟨R,?_⟩
  have G:actualLogJacobianAction k Y z w=
      actualLogJacobianAction k Y z (actualCommonLogVector (actualLowerLogMean w))+
      actualLogJacobianAction k Y z (actualRelativeLogVector (actualRelativeLogMean w))+
      actualLogJacobianAction k Y z (actualCenteredLogVector w):=by
    nth_rw 1 [actual_log_vector_mean_decomposition w]
    simp only [actual_log_jacobian_action_add]
  rw [E,actual_log_jacobian_common_mode] at G
  have P:=congrArg actualCenteredLogVector G
  simp only [actual_centered_log_vector_add,actual_centered_common_mode_zero hN,zero_add] at P
  rw [R] at P
  exact eq_sub_of_add_eq' P.symm

#print axioms actual_log_jacobian_relative_mean
#print axioms actual_log_jacobian_differential_mean_elimination
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
