import AdS4CFT3.M2DunklFiniteCovariance
/-! # Operator-valued Cherednik relations and their Weyl contacts
Keep the full exchange action on test polynomials. These endomorphism
identities allow the all-rank flatness test without a division in
rational functions or a deleted collision locus. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
abbrev Endo (N:ℕ):=Module.End ℂ (Wave N)
def coordinate (i:Fin N):Endo N:=LinearMap.mulLeft ℂ (X i)
def reflectOp (i j:Fin N):Endo N:=(exchange i j).toLinearMap
def bracket {A:Type*}[Ring A](x y:A):A:=x*y-y*x

theorem bracket_self {A:Type*}[Ring A](x:A):bracket x x=0:=sub_self _
theorem bracket_reverse {A:Type*}[Ring A](x y:A):bracket x y= -bracket y x:=by unfold bracket;abel
theorem bracket_neg_left {A:Type*}[Ring A](x y:A):bracket (-x) y= -bracket x y:=by unfold bracket;noncomm_ring
theorem bracket_smul_right {A:Type*}[Ring A][Algebra ℂ A](c:ℂ)(x y:A):bracket x (c • y)=c • bracket x y:=by
  simp only [bracket,mul_smul_comm,smul_mul_assoc,smul_sub]
theorem bracket_unit_sub {A:Type*}[Ring A](x y:A):bracket x (1-y)= -bracket x y:=by unfold bracket;noncomm_ring
theorem bracket_sum {A ι:Type*}[Ring A](x:A)(s:Finset ι)(f:ι→A):
    bracket x (∑i∈s,f i)=∑i∈s,bracket x (f i):=by
  simp only [bracket,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
theorem double_bracket_identity {A:Type*}[Ring A](x y z:A):
    bracket (bracket x y) z=bracket x (bracket y z)-bracket y (bracket x z):=by
  unfold bracket;noncomm_ring

theorem full_operator_contact (c:ℂ)(i a:Fin N):
    bracket (D c i) (coordinate a)=
      if i=a then 1-c • (∑j∈univ.erase i,reflectOp i j) else c • reflectOp i a:=by
  apply LinearMap.ext;intro P
  change D c i (X a*P)-X a*D c i P=_
  rw [actual_coordinate_contact]
  by_cases e:i=a
  · subst a;simp only [ite_true]
    change P-C c*(∑j∈univ.erase i,exchange i j P)=P-c • ((∑j∈univ.erase i,reflectOp i j) P)
    rw [LinearMap.sum_apply,Algebra.smul_def];rfl
  · simp only [if_neg e]
    change C c*(exchange i a P)=c • (exchange i a P)
    rw [Algebra.smul_def];rfl

theorem reflection_covariant (c:ℂ)(a b i:Fin N):
    reflectOp a b*D c i=D c (Equiv.swap a b i)*reflectOp a b:=by
  apply LinearMap.ext;intro P;exact swap_D c a b i P

theorem reflection_symmetric (a b:Fin N):reflectOp a b=reflectOp b a:=
  congrArg AlgHom.toLinearMap (swap_pair_symmetric a b)

theorem special_reflection_bracket (c:ℂ)(a b i:Fin N):
    bracket (D c i) (reflectOp a b)=(D c i-D c (Equiv.swap a b i))*reflectOp a b:=by
  rw [bracket,reflection_covariant,sub_mul]

theorem disjoint_reflection_commutes (c:ℂ){a b i:Fin N}(ia:i≠a)(ib:i≠b):
    bracket (D c i) (reflectOp a b)=0:=by
  rw [special_reflection_bracket,Equiv.swap_apply_of_ne_of_ne ia ib,sub_self,zero_mul]

theorem paired_reflection_cancels (c:ℂ)(a b:Fin N):
    bracket (D c a) (reflectOp a b)+bracket (D c b) (reflectOp a b)=0:=by
  rw [special_reflection_bracket,special_reflection_bracket,Equiv.swap_apply_left,
    Equiv.swap_apply_right,←add_mul,sub_add_sub_cancel',sub_self,zero_mul]

theorem only_relevant_reflection (c:ℂ){a b:Fin N}(ne:a≠b):
    (∑j∈univ.erase a,bracket (D c b) (reflectOp a j))=bracket (D c b) (reflectOp a b):=by
  rw [Finset.sum_eq_single b]
  · intro j _ jb;exact disjoint_reflection_commutes c ne.symm (Ne.symm jb)
  · intro no;exact (no (Finset.mem_erase.mpr ⟨ne.symm,mem_univ _⟩)).elim

#print axioms full_operator_contact
#print axioms only_relevant_reflection
end AdS4CFT3.M2DunklFinite

