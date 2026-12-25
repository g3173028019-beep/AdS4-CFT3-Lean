import AdS4CFT3.M2ActualProtectedTracePolynomialFeatures
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # True color contractions are cyclic and invariant under similarity

The literal inventory monomial is exactly the product of
the actual ordered matrix-entry variables. Evaluate it to
recover the original color contractions. For every trace
permutation the finite color sum satisfies C_s(AB)=C_s(BA),
by rotating each slot's intermediate matrix color. Thus
the original polynomial is invariant under matrix similarity
without presupposing a cycle-type count or trace identities.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation
open Finset MvPolynomial
open M2AllRankTraceGram (TraceType Coloring EdgeWord edgeWord)
open M2ActualProtectedTracePolynomialFeatures (EdgeColor MatrixPoly wordExponent exponent_apply literalTrace literalOperator)
open D4FluxActualFiniteTupleWeylOrbits (bag)
variable {N n:ℕ}

abbrev Mat (N:ℕ):=Matrix (Fin N) (Fin N) ℂ

theorem word_product (v:EdgeWord N n):
    (∏i:Fin n,X (v i):MatrixPoly N)=monomial (wordExponent v) 1:=by
  classical
  rw [←Finset.prod_fiberwise' (univ:Finset (Fin n)) v (fun e=>(X e:MatrixPoly N))]
  simp only [Finset.prod_const]
  have E (e:EdgeColor N): (univ.filter (fun i:Fin n=>v i=e)).card=wordExponent v e:=by
    simp [exponent_apply,bag,List.count_ofFn]
  simp_rw [E]
  have I:Finsupp.indicator (univ:Finset (EdgeColor N)) (fun i _=>wordExponent v i)=wordExponent v:=by
    ext e
    simp [Finsupp.indicator]
  rw [prod_X_pow,I]

def contract (s:TraceType n) (A:Mat N):ℂ:=
  ∑u:Coloring N n,∏i:Fin n,A (u i) (u (s i))

def readMatrix (A:Mat N) (e:EdgeColor N):ℂ:=A e.1 e.2

theorem actual_trace_eval (s:TraceType n) (A:Mat N):
    MvPolynomial.eval (readMatrix A) (literalTrace (N:=N) s)=contract s A:=by
  unfold literalTrace contract
  simp only [map_sum]
  apply sum_congr rfl
  intro u _
  rw [←word_product]
  simp only [map_prod,eval_X,readMatrix,edgeWord]

theorem actual_operator_eval (a:TraceType n→ℂ) (A:Mat N):
    MvPolynomial.eval (readMatrix A) (literalOperator (N:=N) a)=∑s:TraceType n,a s*contract s A:=by
  unfold literalOperator
  simp only [map_sum,smul_eq_C_mul,map_mul,eval_C,actual_trace_eval]

def rotateColors (s:TraceType n):Coloring N n≃Coloring N n where
  toFun u:=u∘s
  invFun u:=u∘s.symm
  left_inv u:=by funext i;simp
  right_inv u:=by funext i;simp

theorem contract_cyclic (s:TraceType n) (A B:Mat N):
    contract s (A*B)=contract s (B*A):=by
  classical
  unfold contract
  simp only [Matrix.mul_apply,Fintype.prod_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  conv_rhs => rw [←Equiv.sum_comp (rotateColors (N:=N) s)]
  apply sum_congr rfl
  intro u _
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  have E: (∏i:Fin n,A (u (s i)) (v (s i)))=∏i:Fin n,A (u i) (v i):=
    Equiv.prod_comp s (fun i=>A (u i) (v i))
  change (∏i:Fin n,A (u i) (v i))*(∏i:Fin n,B (v i) (u (s i)))=
    (∏i:Fin n,B (v i) (u (s i)))*(∏i:Fin n,A (u (s i)) (v (s i)))
  rw [E,mul_comm]

theorem contract_similarity (s:TraceType n) (A P Q:Mat N) (H:Q*P=1):
    contract s (P*A*Q)=contract s A:=by
  rw [contract_cyclic s (P*A) Q,←Matrix.mul_assoc,H,Matrix.one_mul]

theorem actual_operator_similarity (a:TraceType n→ℂ) (A P Q:Mat N) (H:Q*P=1):
    MvPolynomial.eval (readMatrix (P*A*Q)) (literalOperator (N:=N) a)=
      MvPolynomial.eval (readMatrix A) (literalOperator (N:=N) a):=by
  rw [actual_operator_eval,actual_operator_eval]
  simp_rw [contract_similarity _ _ _ _ H]

theorem actual_operator_homogeneous (a:TraceType n→ℂ):
    (literalOperator (N:=N) a).IsHomogeneous n:=by
  unfold literalOperator
  apply IsHomogeneous.sum
  intro s _
  rw [smul_eq_C_mul]
  apply IsHomogeneous.C_mul
  unfold literalTrace
  apply IsHomogeneous.sum
  intro u _
  rw [←word_product]
  simpa using (IsHomogeneous.prod (univ:Finset (Fin n)) (fun i=>(X (edgeWord s u i):MatrixPoly N))
    (fun _=>1) (fun i _=>isHomogeneous_X _ _))

end M2ActualProtectedTracePolynomialEvaluation
#print axioms AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation.actual_operator_similarity
