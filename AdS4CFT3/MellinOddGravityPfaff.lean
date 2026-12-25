import AdS4CFT3.MellinOddGravityJetNorm
/-! # Finite Gauss/Pfaff identity for the two actual crossed angular kernels

A rational finite difference proves terminating Chu at complex line
parameters without continuation or numerical interpolation. -/
namespace AdS4CFT3.MellinOddGravityPfaff
open Finset
noncomputable section
variable {K:Type*}[Field K][CharZero K]
def R (a:K):ℕ→K
  | 0=>1
  | n+1=>(a+n)*R a n
def Good (a:K):Prop:=∀i:ℕ,a+i≠0
theorem shift {a:K}(g:Good a)(k:ℕ):Good (a+k):=by intro i;simpa only [Nat.cast_add,add_assoc] using g (k+i)
theorem pos {a:ℚ}(h:0<a):Good a:=fun _=>by positivity
theorem nz {a:K}(g:Good a)(k:ℕ):R a k≠0:=by induction k with
 | zero=>simp [R]
 | succ k h=>exact mul_ne_zero (g k) h
theorem plus (a:K)(m n:ℕ):R a (m+n)=R a m*R (a+m) n:=by
  induction n with
  | zero=>simp [R]
  | succ n ih=>rw [←Nat.add_assoc,R,R,ih];push_cast;ring
theorem one (a:K)(n:ℕ):R a (n+1)=a*R (a+1) n:=by rw [add_comm,plus];simp [R]
def seq (c a:K)(n:ℕ):K:=R c n/R a n
theorem diff (c:K){a:K}(h:Good a):fwdDiff (1:ℕ) (seq c a)=((c-a)/a) • seq c (a+1):=by
  funext n;simp only [fwdDiff,seq,R,Pi.smul_apply,smul_eq_mul]
  have e:=one a n
  have n0:a≠0:=by simpa using h 0
  have g:Good (a+1):=by simpa using shift h 1
  change (a+n)*R a n=a*R (a+1) n at e
  field_simp [n0,h n,nz h n,nz g n]
  linear_combination ((c+n)-(a+n))*R c n*(-e)
theorem iter (c:K){a:K}(h:Good a)(n:ℕ):(fwdDiff (1:ℕ))^[n] (seq c a)=
    ((-1:K)^n*R (a-c) n/R a n) • seq c (a+n):=by
  induction n with
  | zero=>simp [R]
  | succ n ih=>
    rw [Function.iterate_succ_apply',ih,fwdDiff_const_smul,diff c (shift h n),smul_smul,R,R,pow_succ,Nat.cast_succ,←add_assoc]
    congr 1;field_simp [nz h n,h n];ring
theorem sign (n k:ℕ)(hk:k≤n):(-1:K)^k=(-1:K)^n*(-1:K)^(n-k):=by
  conv_rhs=>lhs;rw [←Nat.add_sub_of_le hk,pow_add]
  rw [mul_assoc,←mul_pow];simp
theorem chu (c:K){a:K}(h:Good a)(n:ℕ):
   ∑i∈range (n+1),(-1:K)^i*(n.choose i:K)*R c i/R a i=R (a-c) n/R a n:=by
  have e:=congrFun (iter c h n) 0;rw [fwdDiff_iter_eq_sum_shift] at e
  simp only [nsmul_one,zero_add,Pi.smul_apply,smul_eq_mul,seq,R,Nat.cast_zero,add_zero,
    div_one,mul_one,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] at e
  calc
    _=(-1:K)^n*∑i∈range (n+1),(-1:K)^(n-i)*(n.choose i:K)*(R c i/R a i):=by
      rw [mul_sum];apply sum_congr rfl;intro i hi;rw [sign n i (by have :=mem_range.mp hi;omega)];ring
    _=_:=by rw [e];have u:(-1:K)^n*(-1)^n=1:=by rw [←mul_pow];simp
            linear_combination (R (a-c) n/R a n)*u
theorem binom (c:K){a:K}(h:Good a)(n:ℕ):
    R (a-c) n/(n.factorial:K)=∑i∈range (n+1),
    (-1:K)^i*(R c i/(i.factorial:K))*(R (a+i) (n-i)/((n-i).factorial:K)):=by
  have u:=chu c h n
  have hn:(n.factorial:K)≠0:=by exact_mod_cast n.factorial_ne_zero
  calc
    _=(R a n/(n.factorial:K))*(∑i∈range (n+1),(-1:K)^i*(n.choose i:K)*R c i/R a i):=by rw [u];field_simp [nz h n]
    _=_:=by
      rw [mul_sum];apply sum_congr rfl;intro i hi;have le:i≤n:=by have :=mem_range.mp hi;omega
      have p:=plus a i (n-i);rw [Nat.add_sub_of_le le] at p
      rw [Nat.cast_choose K le,p]
      field_simp [nz h i,hn,show (i.factorial:K)≠0 by exact_mod_cast i.factorial_ne_zero,
        show ((n-i).factorial:K)≠0 by exact_mod_cast (n-i).factorial_ne_zero] <;>ring
theorem rQ (x:ℚ)(n:ℕ):R x n=MellinOddGravityJetQ.R n x:=by induction n with
 | zero=>rfl
 | succ n ih=>rw [R,MellinOddGravityJetQ.R,ih]
theorem rC (x:ℂ)(n:ℕ):R x n=MellinMackMoments.rise x n:=by induction n with
 | zero=>rfl
 | succ n ih=>rw [R,MellinMackMoments.rise,ih]
#print axioms binom
end
end AdS4CFT3.MellinOddGravityPfaff
