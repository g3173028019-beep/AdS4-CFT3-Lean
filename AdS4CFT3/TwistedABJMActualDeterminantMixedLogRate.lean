import AdS4CFT3.TwistedABJMActualDeterminantWeylSourceResponse
/-! # Original unsquared finite determinant mixed log response

Differentiate the actual first Leibniz derivative of the
finite microscopic Jacobian determinant. The mixed numerator
contains one term with the mixed entry derivative and a sum
over two *distinct* determinant factors with the two first
entry derivatives. This formula is exact at all finite
ranks, including possible zero entries (no division by an
entry), and symmetric in the two directions.
At a nonsingular active matrix the mixed logarithmic
determinant derivative is det_mixed/det−det₁ det₂/det².
The denominator is the genuine unsquared determinant, not
a radial surrogate, norm or determinant-square Hessian. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix Filter
variable {I:Type*}[Fintype I][DecidableEq I]

def actualDeterminantMixedRate(M A B C:Matrix I I ℂ):ℂ:=
  ∑σ:Equiv.Perm I,((Equiv.Perm.sign σ:ℤ):ℂ)*
    (∑i:I,((C (σ i) i*∏j∈univ.erase i,M (σ j) j)+
      B (σ i) i*(∑l∈univ.erase i,A (σ l) l*∏j∈(univ.erase i).erase l,M (σ j) j)))

theorem actual_determinant_rate_mixed_path_derivative {Mt Bt:ℂ→Matrix I I ℂ}{M A B C:Matrix I I ℂ}
    (M0:Mt 0=M)(B0:Bt 0=B)
    (MD:∀i j:I,HasDerivAt (fun t=>Mt t i j) (A i j) 0)
    (BD:∀i j:I,HasDerivAt (fun t=>Bt t i j) (C i j) 0):
    HasDerivAt (fun t=>actualDeterminantRate (Mt t) (Bt t)) (actualDeterminantMixedRate M A B C) 0:=by
  unfold actualDeterminantRate actualDeterminantMixedRate
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  have E:=HasDerivAt.fun_finsetProd (u:=(univ:Finset I).erase i) (fun j _=>MD (σ j) j)
  have F:=(BD (σ i) i).mul E
  rw [M0,B0] at F
  exact F.congr_deriv (by simp only [smul_eq_mul,mul_comm])

theorem actual_determinant_two_distinct_slots_symm(M A B:Matrix I I ℂ)(σ:Equiv.Perm I):
    (∑i:I,B (σ i) i*(∑l∈univ.erase i,A (σ l) l*∏j∈(univ.erase i).erase l,M (σ j) j))=
      ∑i:I,A (σ i) i*(∑l∈univ.erase i,B (σ l) l*∏j∈(univ.erase i).erase l,M (σ j) j):=by
  simp only [mul_sum]
  have S(i:I):univ.erase i=univ.filter (fun l:I=>l≠i):=by ext l;simp
  simp_rw [S,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases E:i=j
  · subst j;simp
  · have F:j≠i:=Ne.symm E
    simp only [if_pos E,if_pos F]
    have eraseEq:((univ:Finset I).erase i).erase j=(univ.erase j).erase i:=by ext t;simp [and_comm,and_left_comm]
    rw [←S i,←S j,eraseEq]
    ring

theorem actual_determinant_mixed_rate_symmetric(M A B C:Matrix I I ℂ):
    actualDeterminantMixedRate M A B C=actualDeterminantMixedRate M B A C:=by
  unfold actualDeterminantMixedRate
  apply sum_congr rfl
  intro σ _
  simp only [sum_add_distrib,actual_determinant_two_distinct_slots_symm M A B σ]

def actualDeterminantMixedLogRate(M A B C:Matrix I I ℂ):ℂ:=
  actualDeterminantMixedRate M A B C/M.det-
    actualDeterminantRate M A*actualDeterminantRate M B/M.det^2

theorem actual_determinant_mixed_log_rate_symmetric(M A B C:Matrix I I ℂ):
    actualDeterminantMixedLogRate M A B C=actualDeterminantMixedLogRate M B A C:=by
  unfold actualDeterminantMixedLogRate
  rw [actual_determinant_mixed_rate_symmetric M A B C,mul_comm (actualDeterminantRate M A) (actualDeterminantRate M B)]

theorem actual_determinant_log_rate_mixed_path_derivative {Mt Bt:ℂ→Matrix I I ℂ}{M A B C:Matrix I I ℂ}
    (M0:Mt 0=M)(B0:Bt 0=B)(D:M.det≠0)
    (MD:∀i j:I,HasDerivAt (fun t=>Mt t i j) (A i j) 0)
    (BD:∀i j:I,HasDerivAt (fun t=>Bt t i j) (C i j) 0):
    HasDerivAt (fun t=>actualDeterminantRate (Mt t) (Bt t)/(Mt t).det) (actualDeterminantMixedLogRate M A B C) 0:=by
  have E:=(actual_determinant_rate_mixed_path_derivative M0 B0 MD BD).fun_div
    (actual_matrix_determinant_derivative M0 MD) (by rw [M0];exact D)
  rw [M0,B0] at E
  apply E.congr_deriv
  unfold actualDeterminantMixedLogRate
  field_simp [D] <;>ring

#print axioms actual_determinant_rate_mixed_path_derivative
#print axioms actual_determinant_mixed_log_rate_symmetric
#print axioms actual_determinant_log_rate_mixed_path_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
