import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic
/-! # Finite interpolation bound for a pure-leading deformation of the Bethe rows
At zeros of equations x_i^D=P_i(x) with deg P_i<D, the restrictions of
the box of monomials [0,D)^I span all functions on any finite list of
distinct roots. The proof uses interpolation and strict total-degree descent;
no Bézout or zero-dimensional ideal theorem is assumed. -/
noncomputable section
namespace AdS4CFT3.TwistedPureBox
open Finset MvPolynomial Set Module Submodule Classical
variable {K I A:Type*} [Field K] [Fintype I] [Fintype A]
def mon (x:A→I→K)(d:I→ℕ):A→K:=fun a=>∏i,x a i^(d i)
def boxSpan (x:A→I→K)(D:ℕ):Submodule K (A→K):=span K (Set.range (fun e:I→Fin D=>mon x (fun i=>(e i:ℕ))))
private theorem mulmon (x:A→I→K)(d f:I→ℕ)(a:A):mon x d a*mon x f a=mon x (fun i=>d i+f i) a:=by
  simp only [mon,pow_add,prod_mul_distrib]
private theorem strip (x:A→I→K)(d:I→ℕ)(i:I){D:ℕ}(h:D≤d i)(a:A):
    mon x d a=mon x (fun j=>if j=i then d j-D else d j) a*x a i^D:=by
  classical
  let e:=fun j=>if j=i then d j-D else d j
  let f:=fun j=>if j=i then D else 0
  have eq: d=fun j=>e j+f j:=by funext j;by_cases h':j=i <;>simp [e,f,h',h,Nat.sub_add_cancel]
  have fg:mon x f a=x a i^D:=by simp [mon,f,Finset.prod_ite_eq',apply_ite]
  calc
    _=mon x (fun j=>e j+f j) a:=congrArg (fun v=>mon x v a) eq
    _=_:=by rw [←mulmon,fg]
theorem all_monomials (x:A→I→K){D:ℕ}(P:I→MvPolynomial I K)(hp:∀i,(P i).totalDegree<D)
    (row:∀a i,x a i^D=MvPolynomial.eval (x a) (P i))(d:I→ℕ):mon x d∈boxSpan x D:=by
  classical
  suffices H:∀n,∀e:I→ℕ,(∑i,e i)=n→mon x e∈boxSpan x D from H _ d rfl
  intro n
  induction n using Nat.strong_induction_on with
  |ind n ih=>
    intro e he
    by_cases small:∀i,e i<D
    · exact subset_span (Set.mem_range.mpr ⟨fun i=>⟨e i,small i⟩,rfl⟩)
    · push_neg at small
      obtain ⟨i,large⟩:=small
      let t:=fun j=>if j=i then e j-D else e j
      have tMass:(∑j,t j)+D=∑j,e j:=by
        rw [←Finset.sum_erase_add _ _ (mem_univ i),←Finset.sum_erase_add _ e (mem_univ i)]
        have same:∑j∈univ.erase i,t j=∑j∈univ.erase i,e j:=sum_congr rfl fun j hj=>by simp [t,(mem_erase.mp hj).1]
        rw [same];simp only [t,ite_true,eq_self];omega
      have de (f:I→₀ℕ)(hf:f∈(P i).support):(∑j,(t j+f j))<n:=by
        have s:(∑j,f j)<D:=by
          have h:=(MvPolynomial.le_totalDegree hf).trans_lt (hp i)
          rwa [Finsupp.sum_fintype] at h
          intro j;rfl
        rw [sum_add_distrib];omega
      have id:mon x e=∑f∈(P i).support,(P i).coeff f • mon x (fun j=>t j+f j):=by
        funext a;rw [strip x e i large a,row a i,MvPolynomial.eval_eq',Finset.mul_sum];simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        apply sum_congr rfl;intro f _;rw [←mulmon];change mon x t a*((P i).coeff f*mon x f a)=(P i).coeff f*(mon x t a*mon x f a);ring
      rw [id];exact (boxSpan x D).sum_mem (fun f hf=>(boxSpan x D).smul_mem _ (ih _ (de f hf) _ rfl))
theorem all_polynomials (x:A→I→K){D:ℕ}(P:I→MvPolynomial I K)(hp:∀i,(P i).totalDegree<D)
    (row:∀a i,x a i^D=MvPolynomial.eval (x a) (P i))(f:MvPolynomial I K):
    (fun a=>MvPolynomial.eval (x a) f)∈boxSpan x D:=by
  classical
  have e:(fun a=>MvPolynomial.eval (x a) f)=∑d∈f.support,f.coeff d • mon x d:=by
    funext a;rw [MvPolynomial.eval_eq'];simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mon]
  rw [e];exact (boxSpan x D).sum_mem (fun d _=>(boxSpan x D).smul_mem _ (all_monomials x P hp row _))
private theorem interpolating (x:A→I→K)(inj:Function.Injective x)(a:A):
    ∃P:MvPolynomial I K,∀b,MvPolynomial.eval (x b) P=if b=a then 1 else 0:=by
  classical
  have vd (b:A)(hb:b≠a):∃i,x a i≠x b i:=by
    by_contra! h;exact hb ((inj (funext h)).symm)
  let ix: (b:A)→b≠a→I:=fun b h=>Classical.choose (vd b h)
  let F (b:A):MvPolynomial I K:=if h:b=a then 1 else C ((x a (ix b h)-x b (ix b h))⁻¹)*(X (ix b h)-C (x b (ix b h)))
  have diag (b:A):MvPolynomial.eval (x a) (F b)=1:=by
    by_cases h:b=a
    · simp [F,h]
    · have nz:x a (ix b h)-x b (ix b h)≠0:=sub_ne_zero.mpr (Classical.choose_spec (vd b h))
      simp [F,h,nz]
  have off (b:A)(h:b≠a):MvPolynomial.eval (x b) (F b)=0:=by simp [F,h]
  refine ⟨∏b,F b,?_⟩;intro b;rw [map_prod]
  by_cases h:b=a
  · subst b;simp [diag]
  · rw [if_neg h];exact Finset.prod_eq_zero (mem_univ b) (off b h)
theorem cardinality (x:A→I→K)(inj:Function.Injective x){D:ℕ}(P:I→MvPolynomial I K)(hp:∀i,(P i).totalDegree<D)
    (row:∀a i,x a i^D=MvPolynomial.eval (x a) (P i)):
    Fintype.card A≤D^(Fintype.card I):=by
  classical
  have top:boxSpan x D=⊤:=by
    apply eq_top_iff.mpr;intro f _
    have H(a:A):(fun b:A=>if b=a then (1:K) else 0)∈boxSpan x D:=by
      obtain ⟨P',h⟩:=interpolating x inj a
      convert all_polynomials x P hp row P' using 1;funext b;exact (h b).symm
    have W:f=∑a:A,f a • (fun b:A=>if b=a then (1:K) else 0):=by
      funext a;simp [Finset.sum_apply,Pi.smul_apply,mul_ite]
    rw [W];exact (boxSpan x D).sum_mem (fun a _=>(boxSpan x D).smul_mem _ (H a))
  have h:=finrank_le_of_span_eq_top (R:=K) top
  simpa only [Module.finrank_pi,Fintype.card_pi,Fintype.card_fin,Finset.prod_const,card_univ] using h
#print axioms cardinality
end AdS4CFT3.TwistedPureBox
