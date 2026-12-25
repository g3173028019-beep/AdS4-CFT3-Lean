import AdS4CFT3.M2HiggsMixedTraceCenter
/-! # Independent polynomial translation coordinates of the common brane center
The auxiliary variables T_x,T_y are independent of every old brane
coordinate. Sending X_i to centered X_i+T_x (and likewise for y)
lets us split a polynomial uniquely by its center dependence. -/
noncomputable section
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}
abbrev Translated (N:ℕ):=MvPolynomial Bool (Functions N)
def decomposeCenter (N:ℕ):Functions N→ₐ[ℂ] Translated N:=
  MvPolynomial.aeval (fun a:Coordinate N=>C (relativeVariable a)+X a.2)

theorem decompose_constant (c:ℂ):decomposeCenter N (C c)=C (C c):=(decomposeCenter N).commutes c
theorem decompose_variable (a:Coordinate N):decomposeCenter N (X a)=C (relativeVariable a)+X a.2:=by
  simp [decomposeCenter]

theorem relative_sums_zero [NeZero N] (s:Bool):(∑i:Fin N,relativeVariable (i,s))=0:=by
  simp only [relativeVariable,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,barycenter,←mul_assoc,bary_scale,one_mul,sub_self]

theorem independent_barycenter [NeZero N] (s:Bool):decomposeCenter N (barycenter N s)=X s:=by
  rw [barycenter,map_mul,decompose_constant,map_sum]
  simp only [decompose_variable,Finset.sum_add_distrib,←map_sum,relative_sums_zero,map_zero,zero_add,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have lifted:C (C (N:ℂ)⁻¹:Functions N)*(N:Translated N)=1:=by
    rw [←map_natCast C N,←map_mul,mul_comm,bary_scale,map_one]
  rw [←mul_assoc,lifted,one_mul]

theorem independent_relative [NeZero N] (a:Coordinate N):
    decomposeCenter N (relativeVariable a)=C (relativeVariable a):=by
  change decomposeCenter N (X a-barycenter N a.2)=_
  rw [map_sub,decompose_variable,independent_barycenter,add_sub_cancel_right]
theorem projected_is_coefficient [NeZero N] (P:Functions N):
    decomposeCenter N (projectCenter N P)=C (projectCenter N P):=by
  induction P using MvPolynomial.induction_on with
  | C c=>rw [show projectCenter N (C c)=C c from (projectCenter N).commutes _,decompose_constant]
  | add P Q p q=>simp only [map_add,p,q]
  | mul_X P a p=>simp only [map_mul,projector_generator,independent_relative,p]

theorem decompose_reassembles (P:Functions N):
    MvPolynomial.eval (barycenter N) (decomposeCenter N P)=P:=by
  induction P using MvPolynomial.induction_on with
  | C c=>rw [decompose_constant,MvPolynomial.eval_C]
  | add P Q p q=>simp only [map_add,p,q]
  | mul_X P a p=>
    simp only [map_mul,p,decompose_variable,map_add,MvPolynomial.eval_C,MvPolynomial.eval_X,
      relativeVariable,sub_add_cancel]
theorem coefficients_are_centered [NeZero N] (P:Functions N):
    MvPolynomial.map (projectCenter N).toRingHom (decomposeCenter N P)=decomposeCenter N P:=by
  induction P using MvPolynomial.induction_on with
  | C c=>rw [decompose_constant,MvPolynomial.map_C];exact congrArg C ((projectCenter N).commutes c)
  | add P Q p q=>simp only [map_add,p,q]
  | mul_X P a p=>simp only [map_mul,p,decompose_variable,map_add,MvPolynomial.map_C,MvPolynomial.map_X,
      show (projectCenter N).toRingHom (relativeVariable a)=relativeVariable a from projector_relative a]

theorem coefficient_permutation (g:Equiv.Perm (Fin N))(P:Functions N):
    MvPolynomial.map (action g).toRingHom (decomposeCenter N P)=decomposeCenter N (action g P):=by
  induction P using MvPolynomial.induction_on with
  | C c=>
    rw [decompose_constant,MvPolynomial.map_C,show action g (C c)=C c from (action g).commutes c,decompose_constant]
    exact congrArg C ((action g).commutes c)
  | add P Q p q=>simp only [map_add,p,q]
  | mul_X P a p=>
    simp only [map_mul,p,decompose_variable,map_add,MvPolynomial.map_C,MvPolynomial.map_X]
    rw [show action g (X a)=X (relabel g a) from MvPolynomial.rename_X _ _,decompose_variable]
    congr 2;exact congrArg (fun F:Functions N=>(C F:Translated N)) (relative_weyl g a)

theorem coefficient_in_relative_ring [NeZero N] (P:invariantRing N)(k:Bool→₀ℕ):
    (decomposeCenter N P.val).coeff k∈relativeRing N:=by
  constructor
  · intro g
    have e:=congrArg (fun U:Translated N=>U.coeff k) (coefficient_permutation g P.val)
    rw [show action g P.val=P.val from P.property g] at e
    change (action g).toRingHom ((decomposeCenter N P.val).coeff k)=_
    exact (MvPolynomial.coeff_map (action g).toRingHom (decomposeCenter N P.val) k).symm.trans e
  · have e:=congrArg (fun U:Translated N=>U.coeff k) (coefficients_are_centered P.val)
    change (projectCenter N).toRingHom ((decomposeCenter N P.val).coeff k)=_
    exact (MvPolynomial.coeff_map (projectCenter N).toRingHom (decomposeCenter N P.val) k).symm.trans e

#print axioms independent_barycenter
#print axioms coefficient_in_relative_ring
end AdS4CFT3.M2HiggsMixedTrace

