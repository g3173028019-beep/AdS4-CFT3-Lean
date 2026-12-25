import AdS4CFT3.M2DunklFiniteOperatorRows
/-! # Flatness of the polynomial Dunkl operators, including the diagonals
The double commutator with every coordinate vanishes by Weyl
covariance. The remaining operator commutes with multiplication and
kills constants, hence vanishes on all polynomials. This proves
[D_i,D_j]=0 without a rational-function representation or a presumed
all-orders Cherednik identity. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}

theorem disjoint_double_contact (c:ℂ){i j a:Fin N}(ij:i≠j)(ia:i≠a)(ja:j≠a):
    bracket (bracket (D c i) (D c j)) (coordinate a)=0:=by
  rw [double_bracket_identity,full_operator_contact,full_operator_contact]
  simp only [if_neg ja,if_neg ia,bracket_smul_right,disjoint_reflection_commutes c ij ia,
    disjoint_reflection_commutes c ij.symm ja,smul_zero,sub_self]

theorem repeated_double_contact (c:ℂ){i j:Fin N}(ij:i≠j):
    bracket (bracket (D c i) (D c j)) (coordinate i)=0:=by
  rw [double_bracket_identity,full_operator_contact,full_operator_contact]
  simp only [if_neg ij.symm,ite_true,bracket_smul_right,bracket_unit_sub,bracket_sum,
    only_relevant_reflection c ij,sub_neg_eq_add,←smul_add]
  rw [reflection_symmetric j i,paired_reflection_cancels,smul_zero]

theorem second_commutes_with_coordinates (c:ℂ)(i j a:Fin N):
    bracket (bracket (D c i) (D c j)) (coordinate a)=0:=by
  by_cases same:i=j
  · subst j;simp [bracket]
  by_cases x:i=a
  · subst a;exact repeated_double_contact c same
  by_cases y:j=a
  · subst a
    rw [bracket_reverse (D c i) (D c j),bracket_neg_left,repeated_double_contact c (Ne.symm same),neg_zero]
  exact disjoint_double_contact c same x y

theorem commutes_with_multiplication_step (T:Endo N)(i:Fin N)
    (central:bracket T (coordinate i)=0)(P:Wave N):T (X i*P)=X i*T P:=by
  have e:T*coordinate i=coordinate i*T:=sub_eq_zero.mp central
  exact congrArg (fun A:Endo N=>A P) e

theorem constant_is_killed (c:ℂ)(i:Fin N)(z:ℂ):D c i (C z)=0:=by
  have sym:(C z:Wave N).IsSymmetric:=fun g=>MvPolynomial.rename_C g z
  rw [acts_on_invariants c i _ sym,pderiv_C]

/-- Only the actual multiplication generators and constants are used.
No convergence or faithfulness of an external operator state enters. -/
theorem zero_on_polynomials (T:Endo N)(central:∀i:Fin N,bracket T (coordinate i)=0)
    (base:∀z:ℂ,T (C z)=0)(P:Wave N):T P=0:=by
  induction P using MvPolynomial.induction_on with
  | C z=>exact base z
  | add P Q p q=>rw [map_add,p,q,add_zero]
  | mul_X P i p=>rw [mul_comm,commutes_with_multiplication_step T i (central i),p,mul_zero]

theorem all_dunkl_commute (c:ℂ)(i j:Fin N):bracket (D c i) (D c j)=0:=by
  apply LinearMap.ext;intro P
  apply zero_on_polynomials _ (second_commutes_with_coordinates c i j) _ P
  intro z;change D c i (D c j (C z))-D c j (D c i (C z))=0
  rw [constant_is_killed,constant_is_killed,map_zero,map_zero,sub_zero]

theorem genuine_flat_polynomial_representation (c:ℂ)(i j:Fin N)(P:Wave N):
    D c i (D c j P)=D c j (D c i P):=by
  have e:D c i*D c j=D c j*D c i:=sub_eq_zero.mp (all_dunkl_commute c i j)
  exact congrArg (fun A:Endo N=>A P) e

#print axioms second_commutes_with_coordinates
#print axioms genuine_flat_polynomial_representation
end AdS4CFT3.M2DunklFinite

