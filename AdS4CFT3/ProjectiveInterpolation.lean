import AdS4CFT3.ProjectiveHolomorphic
import Mathlib.LinearAlgebra.Lagrange
/-! A finite grid Lagrange reconstruction, dimension by dimension:
a function polynomial of bounded degree on all affine complex lines
is a genuine multivariate polynomial. No algebraicity is assumed of
the projective holomorphic wavefunctions to which this will be applied. -/
noncomputable section
namespace AdS4CFT3.ProjectiveInterpolation
open ProjectiveHolomorphic MvPolynomial
open scoped BigOperators
def node {N:ℕ} (i:Fin (N+1)):ℂ:=(i.val:ℂ)
theorem inject_nodes (N:ℕ):Function.Injective (@node N):=by intro i j e;unfold node at e;apply Fin.ext;exact_mod_cast e
def basis (N:ℕ) (i:Fin (N+1)):Polynomial ℂ:=Lagrange.basis Finset.univ node i
theorem lagrange (N:ℕ) (q:Polynomial ℂ) (hq:q.natDegree≤N) (z:ℂ):
    q.eval z=∑i:Fin (N+1),q.eval (node i)*(basis N i).eval z:=by
  have h:q.degree<(Finset.univ:Finset (Fin (N+1))).card:=by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_withBot,WithBot.coe_lt_coe];omega
  have eq:=Lagrange.eq_interpolate (f:=q) (inject_nodes N).injOn h
  calc q.eval z=Polynomial.eval z (Lagrange.interpolate Finset.univ node (fun i=>q.eval (node i))):=congrArg (Polynomial.eval z) eq
       _=_:=by simp [Lagrange.interpolate_apply,basis,Polynomial.eval_finsetSum]
def atom {d:ℕ} (i:Fin d) (p:Polynomial ℂ):MvPolynomial (Fin d) ℂ:=p.eval₂ C (X i)
theorem atom_eval {d:ℕ} (i:Fin d) (p:Polynomial ℂ) (x:A d):eval x (atom i p)=p.eval (x i):=by
  have Cid:(eval x).comp (C:ℂ→+*MvPolynomial (Fin d) ℂ)=RingHom.id ℂ:=by ext c;simp
  rw [atom,Polynomial.hom_eval₂,Cid,eval_X];rfl
def Free (d N:ℕ) (f:A d→ℂ):Prop:=∀a b:A d,∃q:Polynomial ℂ,q.natDegree≤N ∧ ∀t:ℂ,f (a+t • b)=q.eval t
theorem finite_polynomial (d N:ℕ) (f:A d→ℂ) (h:Free d N f):
    ∃P:MvPolynomial (Fin d) ℂ,∀x,eval x P=f x:=by
  classical
  induction d with
  | zero =>
    refine ⟨C (f 0),fun x=>?_⟩;rw [eval_C,Subsingleton.elim x (0:A 0)]
  | succ d ih =>
    let g (i:Fin (N+1)) (v:A d):ℂ:=f (Fin.cons (node i) v)
    have conv (α β t:ℂ) (a b:A d):
        (Fin.cons α a:A (d+1))+t • Fin.cons β b=Fin.cons (α+t*β) (a+t • b):=by
      funext i;exact Fin.cases (by simp) (fun j=>by simp) i
    have hg (i:Fin (N+1)):Free d N (g i):=by
      intro a b;obtain ⟨q,hq,e⟩:=h (Fin.cons (node i) a) (Fin.cons 0 b);refine ⟨q,hq,fun t=>?_⟩;simpa only [conv,mul_zero,add_zero] using e t
    choose p hp using fun i=>ih (g i) (hg i)
    refine ⟨∑i:Fin (N+1),rename Fin.succ (p i)*atom 0 (basis N i),fun x=>?_⟩
    let tail:A d:=fun i=>x i.succ
    obtain ⟨q,hq,e⟩:=h (Fin.cons 0 tail) (Fin.cons 1 0)
    have L (t:ℂ):f (Fin.cons t tail)=q.eval t:=by simpa only [conv,mul_one,zero_add,smul_zero,add_zero] using e t
    have orig:Fin.cons (x 0) tail=x:=by funext i;exact Fin.cases rfl (fun _=>rfl) i
    simp only [map_sum,map_mul,eval_rename,atom_eval]
    have res (i:Fin (N+1)):eval (x ∘ Fin.succ) (p i)=q.eval (node i):=(hp i tail).trans (L _)
    simp_rw [res];rw [←lagrange N q hq,←L,orig]
end AdS4CFT3.ProjectiveInterpolation
#print axioms AdS4CFT3.ProjectiveInterpolation.finite_polynomial
