import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic
/-! # Gauge invariance of every rank-two slot contraction as a polynomial identity
For any cycle permutation, the unrestricted color sum of AB equals
that of BA: the internal and external index assignments can be
exchanged and rotated along the directed cycles. The proof does not
require a decomposition into cycles, diagonalizability or invertibility.
It applies to a whole product of traces, with all finite-rank relations. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2GaugeClosedTrace
open Finset Matrix
variable {I R:Type*}[Fintype I][CommRing R]
abbrev ColorMatrix (R:Type*):=Matrix Bool Bool R

def tensor (s:Equiv.Perm I)(A:ColorMatrix R):R:=
  ∑x:I→Bool,∏i:I,A (x i) (x (s i))

def rewire (s:Equiv.Perm I):(I→Bool)≃(I→Bool) where
  toFun x:=fun i=>x (s i)
  invFun x:=fun i=>x (s.symm i)
  left_inv x:=by funext i;exact congrArg x (s.apply_symm_apply i)
  right_inv x:=by funext i;exact congrArg x (s.symm_apply_apply i)

def doubleWeight (s:Equiv.Perm I)(A B:ColorMatrix R)(x y:I→Bool):R:=
  (∏i:I,A (x i) (y i))*(∏i:I,B (y i) (x (s i)))

theorem expand_letters (s:Equiv.Perm I)(A B:ColorMatrix R):
    tensor s (A*B)=∑x:I→Bool,∑y:I→Bool,doubleWeight s A B x y:=by
  unfold tensor
  apply Finset.sum_congr rfl;intro x _
  simp only [Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib,doubleWeight]

theorem pulled_edge (s:Equiv.Perm I)(A B:ColorMatrix R)(x y:I→Bool):
    doubleWeight s A B x y=doubleWeight s B A y (rewire s x):=by
  unfold doubleWeight;change _=(∏i:I,B (y i) (x (s i)))*(∏i:I,A (x (s i)) (y (s i)))
  rw [Equiv.prod_comp s (fun i=>A (x i) (y i)),mul_comm]

theorem closed_traces_cycle (s:Equiv.Perm I)(A B:ColorMatrix R):tensor s (A*B)=tensor s (B*A):=by
  rw [expand_letters,expand_letters,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro y _
  simp_rw [pulled_edge s A B]
  exact Equiv.sum_comp (rewire s) (doubleWeight s B A y)

theorem scalar_letter (s:Equiv.Perm I)(r:R)(A:ColorMatrix R):tensor s (r • A)=r^Fintype.card I*tensor s A:=by
  unfold tensor
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Finset.mul_sum]

theorem true_gauge_invariance (s:Equiv.Perm I)(A G H:ColorMatrix R)(inv:H*G=1):
    tensor s (G*A*H)=tensor s A:=by
  rw [mul_assoc,closed_traces_cycle s G (A*H),mul_assoc,inv,mul_one]

theorem cancel_intertwiner (s:Equiv.Perm I)(A B S H:ColorMatrix R)(r:R)
    (h:A*S=S*B)(sh:S*H=r • (1:ColorMatrix R))(hs:H*S=r • (1:ColorMatrix R)):
    r^Fintype.card I*tensor s A=r^Fintype.card I*tensor s B:=by
  rw [←scalar_letter,←scalar_letter]
  calc
    tensor s (r • A)=tensor s (A*(S*H)):=by rw [sh,mul_smul_comm,mul_one]
    _=tensor s (H*(A*S)):=by rw [←mul_assoc,closed_traces_cycle]
    _=tensor s (r • B):=by rw [h,←mul_assoc,hs,smul_mul_assoc,one_mul]

/-- Polynomial intertwiner form: denominators are never introduced.
A nonzero determinant in the generic coordinate ring suffices to cancel,
even though its value on a special noncyclic matrix can be zero. -/
theorem adjugate_intertwining (s:Equiv.Perm I)(A B S:ColorMatrix R)(h:A*S=S*B):
    S.det^Fintype.card I*tensor s A=S.det^Fintype.card I*tensor s B:=by
  rw [←scalar_letter,←scalar_letter]
  calc
    tensor s (S.det • A)=tensor s (A*(S*S.adjugate)):=by rw [Matrix.mul_adjugate,mul_smul_comm,mul_one]
    _=tensor s (S.adjugate*(A*S)):=by rw [←mul_assoc,closed_traces_cycle]
    _=tensor s (S.det • B):=by rw [h,←mul_assoc,Matrix.adjugate_mul,smul_mul_assoc,one_mul]

#print axioms closed_traces_cycle
#print axioms adjugate_intertwining
end AdS4CFT3.M2GaugeClosedTrace
