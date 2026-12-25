import AdS4CFT3.M2DunklFiniteCutFunctional
import AdS4CFT3.M2DunklFiniteCyclicTraceChannels
/-! # Closed scalar channels after subtraction of the genuine Weyl average
A single output trace, an unordered product of two, and a cyclic
product of three behave differently. Cut subtraction produces σ₂ in
the first, −c(1+c) in the second, and no third channel at all. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial TraceCensus
variable {N:ℕ}

theorem single_functional (c:ℂ)(n:ℕ):
    cutFunctional n (singleWeight c)=
      ((n:ℂ)+2)*(n+1)*n*(n-1)*(1+c+c^2)/4:=by
  have row(q k:ℕ):singleWeight c q k=(1+c)^2*((k:ℂ)*((q:ℂ)-1))-
    c*((k:ℂ)*((k:ℂ)-1)/2):=by unfold singleWeight;ring
  have sum:cuts n (singleWeight c)=(1+c)^2*cuts n (fun q k=>(k:ℂ)*((q:ℂ)-1))-
      c*cuts n (fun _ k=>(k:ℂ)*((k:ℂ)-1)/2):=by
    simp only [cuts,row,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [functional_on_scalars,sum,row]
  linear_combination normalized_single_residual c n

theorem edge_pair (s t:ℕ):pairWeight s (s+t+2) (s+t+2)=2*((s:ℂ)+t+2)-1-s:=by
  simp only [pairWeight,if_pos (show s+2≤s+t+2 by omega),if_pos (show s<s+t+2 by omega)]
  push_cast;ring

theorem pair_functional_symmetrized (s t:ℕ):
    cutFunctional (s+t+2) (pairWeight s)+cutFunctional (s+t+2) (pairWeight t)=
      3*((s:ℂ)+t+4)*(s+1)*(t+1):=by
  have e:pairWeight t (s+t+2) (s+t+2)=2*((s:ℂ)+t+2)-1-t:=by
    rw [Nat.add_comm s t,edge_pair];ring
  have sc:cuts (s+t+2) (pairWeight s)=cubicDoubleWeight s t:=rfl
  have tc:cuts (s+t+2) (pairWeight t)=cubicDoubleWeight t s:=by rw [Nat.add_comm s t];rfl
  rw [functional_on_scalars,functional_on_scalars,sc,tc,edge_pair,e]
  push_cast;linear_combination symmetric_double_residual s t

theorem triple_functional (m s t u:ℕ)(deg:s+t+u=m):
    cutFunctional (m+2) (tripleWeight s t)=tripleRemainder m s t u:=by
  subst m
  rw [functional_on_scalars,show tripleWeight s t (s+t+u+2) (s+t+u+2)=1 by
    unfold tripleWeight;simp [show s+t+2≤s+t+u+2 by omega,show t<s+t+u+2 by omega]]
  change _*1-6*cubicTripleWeight s t u=_
  unfold tripleRemainder;push_cast;ring

theorem reverse_pair_trace (m s:ℕ)(h:s≤m):pairTrace N m (m-s)=pairTrace N m s:=by
  simp only [pairTrace,show m-(m-s)=s by omega,mul_comm]

def finalDouble (N m:ℕ):Wave N:=
  ∑s∈range (m+1),(((s:ℂ)+1)*(((m-s:ℕ):ℂ)+1)) • pairTrace N m s

theorem complete_pair_transfer (m:ℕ):
    (∑s∈range (m+1),(cutFunctional (m+2) (pairWeight s)) • pairTrace N m s)=
       ((3/2:ℂ)*((m:ℂ)+4)) • finalDouble N m:=by
  let S:=∑s∈range (m+1),cutFunctional (m+2) (pairWeight s) • pairTrace N m s
  have rev:(∑s∈range (m+1),cutFunctional (m+2) (pairWeight (m-s)) • pairTrace N m s)=S:=by
    unfold S
    have h:=Finset.sum_range_reflect (fun s=>cutFunctional (m+2) (pairWeight s) • pairTrace N m s) (m+1)
    rw [←h];apply Finset.sum_congr rfl;intro s hs
    have sm:s≤m:=by have z:=mem_range.mp hs;omega
    simp only [show m+1-1-s=m-s by omega,reverse_pair_trace m s sm]
  have twice:S+S=(3*((m:ℂ)+4)) • finalDouble N m:=by
    nth_rw 2 [←rev];unfold S finalDouble
    rw [←Finset.sum_add_distrib,Finset.smul_sum]
    apply Finset.sum_congr rfl;intro s hs
    have h:s+(m-s)=m:=by have z:=mem_range.mp hs;omega
    have c:=pair_functional_symmetrized s (m-s);rw [h] at c
    have hc:(s:ℂ)+((m-s:ℕ):ℂ)=(m:ℂ):=by exact_mod_cast h
    rw [hc] at c;rw [←add_smul,c,smul_smul];congr 1;ring
  change S=_
  calc
    _=(1/2:ℂ) • (S+S):=by module
    _=_:=by rw [twice,smul_smul];congr 1;ring

theorem complete_triple_transfer (m:ℕ):
    (∑p:Places m,cutFunctional (m+2) (tripleWeight (back p) (front p)) •
      tripleTrace N m (front p) (back p))=0:=by
  calc
    _=tripleChannel N m (fun s t u=>tripleRemainder m u s t):=by
      unfold tripleChannel;apply Finset.sum_congr rfl;intro p _
      have deg:back p+front p+middle p=m:=by have h:=fills_all_gaps p;omega
      rw [triple_functional _ _ _ _ deg,scalar_as_constant]
      unfold tripleTrace tripleValue middle;ring
    _=tripleChannel N m (fun s t u=>tripleRemainder m t u s):=
      cyclic_channel m (fun s t u=>tripleRemainder m t u s)
    _=0:=by rw [cyclic_channel,actual_triple_tail_vanishes]

#print axioms single_functional
#print axioms complete_pair_transfer
#print axioms complete_triple_transfer
end AdS4CFT3.M2DunklFinite
