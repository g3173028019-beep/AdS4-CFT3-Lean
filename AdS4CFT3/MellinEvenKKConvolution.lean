import AdS4CFT3.MellinDescendantWeights
import Mathlib.Algebra.BigOperators.NatAntidiagonal
/-! # Exact central-factorial convolution of the even S⁷ KK tower

In the R⁴|R⁴ cut the angular multiplicity factor is d²(d²−1)(d²−4)
with d=p+1; equivalently 360 times the S⁷ harmonic multiplicity of
degree p−2. The two half-integer gamma ratios turn its sum over true
intermediate KK charges into an exactly soluble symmetric convolution. -/
namespace AdS4CFT3.MellinEvenKKConvolution
open Finset MellinTwistFourOPE
noncomputable section
def H (n:ℕ):ℚ:=hf (n+1)/n.factorial
theorem Hsucc (n:ℕ):((n:ℚ)+1)*H (n+1)=((n:ℚ)+3/2)*H n:=by
  unfold H;rw [MellinDescendantWeights.hf_succ (n+1),Nat.factorial_succ]
  push_cast;field_simp <;>ring
def P : Fin 4→ℚ→ℚ
  | 0,_=>1
  | 1,x=>x^2
  | 2,x=>x^2*(x^2-1)
  | 3,x=>x^2*(x^2-1)*(x^2-4)
def prev (j:Fin 4):Fin 4:=⟨j.val-1,by have h:=j.isLt;omega⟩
def edge : Fin 4→ℚ→ℚ
  | 0,_=>0
  | 1,n=>n+3
  | 2,n=>6*(n+4)
  | 3,n=>15*(n+5)
def diag (j:Fin 4)(n:ℚ):ℚ:=n+2*j.val+3
theorem transition (j:Fin 4)(x y:ℚ):
    (x+3/2)*P j (x+1-y)+(y+3/2)*P j (x-(y+1))=
      diag j (x+y)*P j (x-y)+edge j (x+y)*P (prev j) (x-y):=by
  fin_cases j <;>norm_num [P,edge,diag,prev] <;>ring
def M (j:Fin 4)(N:ℕ):ℚ:=∑p∈antidiagonal N,H p.1*H p.2*P j ((p.1:ℚ)-p.2)
theorem transport (j:Fin 4)(N:ℕ):((N:ℚ)+1)*M j (N+1)=diag j N*M j N+edge j N*M (prev j) N:=by
  let z:=fun (a b:ℕ)=>H a*H b*P j ((a:ℚ)-b)
  change ((N:ℚ)+1)*(∑p∈antidiagonal (N+1),z p.1 p.2)=_
  rw [mul_sum]
  have s: (∑p∈antidiagonal (N+1),((N:ℚ)+1)*z p.1 p.2)=
      (∑p∈antidiagonal (N+1),(p.1:ℚ)*z p.1 p.2)+(∑p∈antidiagonal (N+1),(p.2:ℚ)*z p.1 p.2):=by
    rw [←sum_add_distrib];apply sum_congr rfl;intro p hp
    have v:=mem_antidiagonal.mp hp
    have q:(p.1:ℚ)+p.2=(N:ℚ)+1:=by exact_mod_cast v
    rw [←q,add_mul]
  rw [s,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ' (f:=fun p=>(p.2:ℚ)*z p.1 p.2)]
  simp only [Nat.cast_zero,zero_mul,zero_add,Nat.cast_add,Nat.cast_one]
  unfold M;rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro p hp
  have v:(p.1:ℚ)+p.2=N:=by exact_mod_cast mem_antidiagonal.mp hp
  rw [←v]
  simp only [z,Nat.cast_add,Nat.cast_one]
  have h₁:=Hsucc p.1;have h₂:=Hsucc p.2;have tr:=transition j (p.1:ℚ) (p.2:ℚ)
  linear_combination H p.2*P j (p.1+1-p.2)*h₁+H p.1*P j (p.1-(p.2+1))*h₂+H p.1*H p.2*tr
def closed : Fin 4→ℚ→ℚ
  | 0,n=>(n+1)*(n+2)/8
  | 1,n=>n*(n+1)*(n+2)*(n+3)/32
  | 2,n=>n*(n-1)*(n+1)*(n+2)*(n+3)*(n+4)/64
  | 3,n=>5*n*(n-2)*(n-1)*(n+1)*(n+2)*(n+3)*(n+4)*(n+5)/512
theorem exact_sum (N:ℕ)(j:Fin 4):M j N=closed j N:=by
  induction N generalizing j with
  | zero=>fin_cases j <;>norm_num [M,P,H,hf,closed,Nat.factorial,Nat.doubleFactorial]
  | succ N ih=>
    apply mul_left_cancel₀ (a:=(N:ℚ)+1) (by positivity)
    rw [transport,ih,ih];push_cast
    fin_cases j <;>norm_num [closed,diag,edge,prev] <;>ring
def measure (m b:ℕ):ℚ:=P 3 (2*(b:ℚ)+3)*H (m+b+3)*H (m-b)
def weight (m:ℕ):ℚ:=let x:ℚ:=m;
  5*(x+1)*(x+2)*(x+3)*(x+4)*(2*x+1)*(2*x+3)*(2*x+5)*(2*x+7)/64
theorem fold (m:ℕ):∑b∈range (m+1),measure m b=weight m:=by
  let N:=2*m+3
  let T:=fun i:ℕ=>H i*H (N-i)*P 3 ((i:ℚ)-(N-i:ℕ))
  have symm (i:ℕ)(hi:i≤N):T (N-i)=T i:=by
    simp only [T,Nat.sub_sub_self hi];unfold P;ring
  have split : (∑i∈range (N+1),T i)=2*(∑i∈range (m+2),T i):=by
    rw [show N+1=(m+2)+(m+2) by dsimp [N];omega,sum_range_add]
    have r:(∑i∈range (m+2),T (m+2+i))=∑i∈range (m+2),T i:=by
      rw [←sum_range_reflect (f:=T) (m+2)]
      apply sum_congr rfl;intro i hi
      have h:=mem_range.mp hi
      have e:m+2+i=N-(m+2-1-i):=by dsimp [N];omega
      rw [e,symm _ (by dsimp [N];omega)]
    rw [r];ring
  have mid:T (m+1)=0:=by
    have e:N-(m+1)=m+2:=by dsimp [N];omega
    simp only [T,e,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,P];ring
  have lo:(∑i∈range (m+1),T i)=∑b∈range (m+1),measure m b:=by
    rw [←sum_range_reflect (f:=T) (m+1)]
    apply sum_congr rfl;intro i hi;have h:=mem_range.mp hi
    have e:m+1-1-i=m-i:=by omega
    have v:N-(m-i)=m+i+3:=by dsimp [N];omega
    simp only [T,e,v,measure,Nat.cast_sub (show i≤m by omega),Nat.cast_add,Nat.cast_ofNat,P];ring
  have u:=exact_sum N 3
  have eq:M 3 N=∑i∈range (N+1),T i:=Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _
  rw [eq,split,sum_range_succ,mid,add_zero,lo] at u
  unfold weight
  dsimp only [N,closed] at u;push_cast at u
  linear_combination u/2
#print axioms fold
end
end AdS4CFT3.MellinEvenKKConvolution
