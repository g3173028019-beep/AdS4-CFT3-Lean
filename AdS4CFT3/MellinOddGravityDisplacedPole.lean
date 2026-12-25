import AdS4CFT3.MellinOddGravityCollinear
/-! # Exact SL(2) inversion of a displaced simple Mellin pole

This reusable identity evaluates the physical finite difference on a
simple pole at -x for arbitrary position x>0 and light-cone weight a.
It is needed for every radial shell, whose poles need not be centered. -/
namespace AdS4CFT3.MellinOddGravityDisplacedPole
open Finset Polynomial
open MellinOddGravityJetQ (R)
open MellinOddGravityThresholdU (anti inv addR rp reciprocal sgn)
open MellinEvenKKR4Sum (f)
noncomputable section
def source (a x:ℚ)(n:ℕ):ℚ:=R n a^2/(f n*R n (2*a-1)*(x+n))
def out (a x:ℚ)(l:ℕ):ℚ:=R l a^2*R l (2*a-1-x)/(R (2*l) (2*a-1)*R (l+1) x)
def pref (a:ℚ)(l:ℕ):ℚ:=R l a^2/(f l*R (2*l) (2*a-1))
theorem product {a x:ℚ}(ha:1≤a)(hx:0<x)(l n:ℕ)(hn:n≤l):anti a l n*source a x n=
    pref a l*((-1:ℚ)^(l-n)*(l.choose n:ℚ)*R l (2*a-1+n)/(x+n)):=by
  have hd:0<2*a-1:=by linarith
  have s:=addR a n (l-n);rw [Nat.add_sub_of_le hn] at s
  have g:=addR (2*a-1) n l
  have t:=addR (2*a-1) (n+l) (l-n)
  rw [show n+l+(l-n)=2*l by omega,g] at t
  unfold anti source pref
  rw [show 2*a+l+n-1=2*a-1+((n+l:ℕ):ℚ) by push_cast;ring,Nat.cast_choose ℚ hn,
    show (l.factorial:ℚ)=f l by rfl,show (n.factorial:ℚ)=f n by rfl,show ((l-n).factorial:ℚ)=f (l-n) by rfl,s,t]
  field_simp [(MellinEvenKKR4Sum.fp _).ne',(rp hd n).ne',(rp (show 0<2*a-1+n by positivity) l).ne',
      (rp (show 0<2*a-1+((n+l:ℕ):ℚ) by positivity) (l-n)).ne',show x+n≠0 by positivity] <;>ring
  simp only [mul_assoc,mul_inv_cancel₀ (rp (show 0< -1+a*2+(n:ℚ) by linarith [Nat.cast_nonneg (α:=ℚ) n]) l).ne',mul_one]
def P (t x:ℚ):ℕ→ℚ[X]
  | 0=>0
  | l+1=>C (R l (t-x))+(X+C (t+l))*P t x l
theorem deg (t x:ℚ)(l:ℕ):(P t x (l+1)).natDegree≤l:=by
  induction l with
  | zero=>simp [P]
  | succ l ih=>
    rw [P];apply natDegree_add_le_of_degree_le
    · simp
    · have p:(X+C (t+(l+1:ℕ):ℚ)).natDegree≤1:=by compute_degree
      exact natDegree_mul_le.trans (by omega)
theorem divide (t x y:ℚ)(l:ℕ):R l (t+y)=R l (t-x)+(x+y)*(P t x l).eval y:=by
  induction l with
  | zero=>simp [R,P]
  | succ l ih=>rw [R,R,P,ih];simp only [eval_add,eval_mul,eval_X,eval_C];ring
theorem inverted {a x:ℚ}(ha:1≤a)(hx:0<x)(l:ℕ):inv a (source a x) l=(-1)^l*out a x l:=by
  let t:=2*a-1
  have z:(∑n∈range (l+1),(-1:ℚ)^(l-n)*(l.choose n:ℚ)*(P t x l).eval (n:ℚ))=0:=by
    cases l with
    | zero=>simp [P]
    | succ l=>
      have e:=MellinEvenKKOrthogonal.difference (P t x (l+1)) (l+1) ((deg t x l).trans_lt (by omega))
      calc
        _=(-1:ℚ)^(l+1)*∑n∈range (l+1+1),(-1:ℚ)^n*((l+1).choose n:ℚ)*(P t x (l+1)).eval (n:ℚ):=by
          rw [mul_sum];apply sum_congr rfl;intro n hn;rw [sgn (l+1) n (by have :=mem_range.mp hn;omega)];ring
        _=0:=by rw [e,mul_zero]
  have value (n:ℕ):R l (t+n)/(x+n)=(P t x l).eval (n:ℚ)+R l (t-x)/(x+n):=by
    rw [divide t x n l];field_simp (disch:=positivity);ring
  have h (n:ℕ)(hn:n∈range (l+1)):anti a l n*source a x n=pref a l*
      (((-1:ℚ)^(l-n)*(l.choose n:ℚ)*(P t x l).eval (n:ℚ))+R l (t-x)*((-1:ℚ)^(l-n)*(l.choose n:ℚ)/(x+n))):=by
    rw [product ha hx _ _ (by have :=mem_range.mp hn;omega),mul_div_assoc,value];ring
  unfold inv;rw [sum_congr rfl h,←mul_sum,sum_add_distrib,←mul_sum,z,zero_add,reciprocal x hx]
  unfold pref out;dsimp only [t]
  field_simp [(MellinEvenKKR4Sum.fp _).ne',(rp hx _).ne',(rp (show 0<2*a-1 by linarith) _).ne'] <;>ring
#print axioms inverted
end
end AdS4CFT3.MellinOddGravityDisplacedPole
