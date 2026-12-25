import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
/-! # The two regular rank-two sphere vacua at the symmetric physical fugacity
Independent small-rank fixture for Faedo, Lee, Nian, Segati, Zheng,
arXiv:2612.24878v1, equations (7)--(11),(43)--(49).
Here k=1, N=2, genus zero, all four fugacities are i. Small/genuine
denominators and distinct colors are imposed explicitly. No discrete
root count from the paper is used in the following elimination.
-/
noncomputable section
namespace AdS4CFT3.Twisted.FaedoSphere
open Complex

/-- Four regular scattering factors in the published multiplicative BAEs. -/
def sct (x t:ℂ):ℂ:=((x-I*t)/(x+I*t))^2
structure Raw (x X t T:ℂ):Prop where
  separateX : x≠X
  separateT : t≠T
  gx : x*sct x t*sct x T=1
  gX : X*sct X t*sct X T=1
  gt : t*sct x t*sct X t=1
  gT : T*sct x T*sct X T=1
  regular : ∀z∈({x,X}:Set ℂ),∀w∈({t,T}:Set ℂ), z-I*w≠0 ∧ z+I*w≠0

theorem raw_common_product {x X t T:ℂ} (a:Raw x X t T):x*X=t*T:=by
  let P:=sct x t*sct x T*sct X t*sct X T
  have A:x*X*P=1:=by calc
    _=(x*sct x t*sct x T)*(X*sct X t*sct X T):=by dsimp [P];ring
    _=1:=by rw [a.gx,a.gX];ring
  have B:t*T*P=1:=by calc
    _=(t*sct x t*sct X t)*(T*sct x T*sct X T):=by dsimp [P];ring
    _=1:=by rw [a.gt,a.gT];ring
  have nz:P≠0:=by intro z;rw [z,mul_zero] at A;exact zero_ne_one A
  exact mul_right_cancel₀ nz (A.trans B.symm)

theorem row_scatter_reduction {x X t T:ℂ} (xy:x*X=t*T) (nz:x≠0)
    (d:x+I*t≠0) (D:x+I*T≠0) :
    sct x t*sct x T=(((x-X)-I*(t+T))/((x-X)+I*(t+T)))^2 := by
  have n₁:(x-I*t)*(x-I*T)=x*((x-X)-I*(t+T)):=by
    ring_nf;rw [I_sq];linear_combination xy
  have n₂:(x+I*t)*(x+I*T)=x*((x-X)+I*(t+T)):=by
    ring_nf;rw [I_sq];linear_combination xy
  unfold sct;rw [←mul_pow,div_mul_div_comm,n₁,n₂,mul_div_mul_left _ _ nz]

theorem col_scatter_reduction {x X t T:ℂ} (xy:x*X=t*T) (nz:t≠0)
    (d:x+I*t≠0) (D:X+I*t≠0) :
    sct x t*sct X t=(((t-T)+I*(x+X))/((t-T)-I*(x+X)))^2 := by
  have n₁:(x-I*t)*(X-I*t)= -t*((t-T)+I*(x+X)):=by
    ring_nf;rw [I_sq];linear_combination xy
  have n₂:(x+I*t)*(X+I*t)= -t*((t-T)-I*(x+X)):=by
    ring_nf;rw [I_sq];linear_combination xy
  unfold sct;rw [←mul_pow,div_mul_div_comm,n₁,n₂,mul_div_mul_left _ _ (neg_ne_zero.mpr nz)]

structure Pair (x X c:ℂ):Prop where
  first : x*((x-X)-c)^2=((x-X)+c)^2
  second : X*((x-X)+c)^2=((x-X)-c)^2
  diff : x≠X
  plus : (x-X)+c≠0
  minus : (x-X)-c≠0

theorem clear_regular_pair {x X c:ℂ} (sep:x≠X)
    (g:x*(((x-X)-c)/((x-X)+c))^2=1)
    (h:X*(((X-x)-c)/((X-x)+c))^2=1):Pair x X c := by
  let A:=(x-X)-c;let B:=(x-X)+c
  have h₁:(X-x)-c= -B:=by dsimp [B];ring
  have h₂:(X-x)+c= -A:=by dsimp [A];ring
  rw [h₁,h₂,neg_div_neg_eq] at h
  change x*(A/B)^2=1 at g
  have bn:B≠0:=by intro z;simp [z] at g
  have an:A≠0:=by intro z;simp [z] at h
  refine ⟨?_,?_,sep,bn,an⟩
  · change x*A^2=B^2;field_simp [bn] at g;linear_combination g
  · change X*B^2=A^2;field_simp [an] at h;linear_combination h

set_option maxHeartbeats 650000 in
theorem raw_to_pairs {x X t T:ℂ}(A:Raw x X t T) :
    Pair x X (I*(t+T)) ∧ Pair t T (-I*(x+X)) := by
  have xy:=raw_common_product A
  have xn:x≠0:=by intro e;have a:=A.gx;simp [e] at a
  have Xn:X≠0:=by intro e;have a:=A.gX;simp [e] at a
  have tn:t≠0:=by intro e;have a:=A.gt;simp [e] at a
  have Tn:T≠0:=by intro e;have a:=A.gT;simp [e] at a
  have d:=A.regular x (by simp) t (by simp)
  have e:=A.regular x (by simp) T (by simp)
  have f:=A.regular X (by simp) t (by simp)
  have g:=A.regular X (by simp) T (by simp)
  constructor
  · apply clear_regular_pair A.separateX
    · have a:=A.gx;rwa [mul_assoc,row_scatter_reduction xy xn d.2 e.2] at a
    · have a:=A.gX;rw [mul_assoc,row_scatter_reduction (X:=x) (by rw [mul_comm X x,xy]) Xn f.2 g.2] at a;exact a
  · apply clear_regular_pair A.separateT
    · have a:=A.gt;rw [mul_assoc,col_scatter_reduction xy tn d.2 f.2] at a
      simpa only [neg_mul,sub_eq_add_neg,neg_neg] using a
    · have a:=A.gT;rw [mul_assoc,col_scatter_reduction (T:=t) (by rw [mul_comm T t,←xy]) Tn e.2 g.2] at a
      simpa only [neg_mul,sub_eq_add_neg,neg_neg] using a

theorem reduced_pair_invariants {x X c:ℂ}(P:Pair x X c):
    x*X=1 ∧ (x+X)^2-4+c^2=2*c*(x+X+2) := by
  let a:=((x-X)-c)^2;let b:=((x-X)+c)^2
  have prod:x*X*(a*b)=1*(a*b):=by
    calc _=(x*a)*(X*b):=by ring
         _=b*a:=by rw [show x*a=b from P.first,show X*b=a from P.second]
         _=_:=by ring
  have one:=mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 P.minus) (pow_ne_zero 2 P.plus)) prod
  have z:(x-X)*((x-X)^2+c^2-2*c*(x+X+2))=0:=by linear_combination P.first-P.second
  have k:=(mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr P.diff)
  exact ⟨one,by linear_combination k+4*one⟩

theorem raw_chambers {x X t T:ℂ} (A:Raw x X t T):
    let p:=x+X;let q:=t+T;let a:=p+I
    x*X=1 ∧ t*T=1 ∧ p=a-I ∧ q=a+I ∧ a^2+4*a+1=0 := by
  let p:=x+X;let q:=t+T
  obtain ⟨u,v⟩:=raw_to_pairs A
  obtain ⟨one,L⟩:=reduced_pair_invariants u;obtain ⟨two,R⟩:=reduced_pair_invariants v
  change p^2-4+(I*q)^2=2*(I*q)*(p+2) at L
  change q^2-4+(-I*p)^2=2*(-I*p)*(q+2) at R
  simp only [mul_pow,neg_sq,I_sq,neg_one_mul] at L R
  have qp:q=p+2*I:=by
    linear_combination (norm:=(ring_nf <;>simp [I_sq] <;>ring)) (I/4)*(L+R)
  refine ⟨one,two,by ring,by change q=_;rw [qp];ring,?_⟩
  change (p+I)^2+4*(p+I)+1=0
  rw [qp] at L
  linear_combination (norm:=(ring_nf <;>simp [I_sq] <;>ring)) (I/2)*L

#print axioms raw_chambers
end AdS4CFT3.Twisted.FaedoSphere
