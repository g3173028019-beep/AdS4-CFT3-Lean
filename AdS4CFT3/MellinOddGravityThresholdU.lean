import AdS4CFT3.MellinOddGravityJetNorm
import AdS4CFT3.MellinEvenKKOrthogonal
/-! # Collinear inversion of the actual single crossed Einstein pole tower

At the first odd threshold the u-side Gauss column becomes the angular
coefficient (a)ₙ² B/[n!(2B)ₙ(B+n)], a=B+1/2. Inverting its SL(2)
collinear blocks reduces to an alternating finite difference. Polynomial
division removes all but the one genuine pole at n=-B. -/
namespace AdS4CFT3.MellinOddGravityThresholdU
open Finset Polynomial MellinOddGravityJetQ
open MellinEvenKKR4Sum (f)
noncomputable section
def BQ (b:ℕ):ℚ:=b+3
def U (b n:ℕ):ℚ:=let B:=BQ b;let a:=aQ b
  R n a^2*B/(f n*R n (2*B)*(B+n))
def side (t:Bool)(b n:ℕ):ℚ:=let a:=aQ b
  f (2*b+6)/(2*f (b+2))*R n a*(if t then 1 else R n a)*rZ t b 0 n/f n
theorem rp {a:ℚ}(h:0<a)(n:ℕ):0<R n a:=by induction n with
 | zero=>simp [R]
 | succ n ih=>rw [R];positivity
theorem addR (a:ℚ)(m n:ℕ):R (m+n) a=R m a*R n (a+m):=by
  induction n with
  | zero=>simp [R]
  | succ n ih=>rw [←Nat.add_assoc,R,ih,R];push_cast;ring
theorem oneR (a:ℚ)(n:ℕ):R (n+1) a=a*R n (a+1):=by
  rw [show n+1=1+n by omega,addR];simp [R]
theorem fac (j n:ℕ):f (j+n)=f j*R n ((j:ℚ)+1):=by
  induction n with
  | zero=>simp [R]
  | succ n ih=>rw [←Nat.add_assoc,MellinKKPhaseGrowth.fs,ih,R];push_cast;ring
theorem someSide (b n:ℕ):side false b n=U b n:=by
  have k:0<BQ b:=by unfold BQ;positivity
  unfold side U rZ ZQ SQ;dsimp only
  rw [show (YN b 0 n)-2=(2*b+5)+n by unfold YN;omega,
    show b+3+0-1=b+2 by omega,fac (2*b+5) n,
    show 2*b+6=(2*b+5)+1 by omega,MellinKKPhaseGrowth.fs]
  unfold YN BQ;push_cast;simp only [Bool.false_eq_true,ite_false,Nat.mul_zero,add_zero]
  ring_nf
  all_goals field_simp (disch:=first | positivity | exact (MellinEvenKKR4Sum.fp _).ne' | apply (rp _ _).ne';positivity) <;>ring
theorem both (b n:ℕ):Q b 0 n=(side true b n+side false b n)/2:=by
  unfold Q side;dsimp only
  simp only [R,Nat.zero_add,if_true,if_false,Bool.false_eq_true,ite_true,ite_false,mul_one,one_mul,show f 0=1 by rfl]
  field_simp [(MellinEvenKKR4Sum.fp _).ne'] <;>ring
def anti (a:ℚ)(l n:ℕ):ℚ:=(-1)^(l-n)*R (l-n) (a+n)^2/(f (l-n)*R (l-n) (2*a+l+n-1))
def inv (a:ℚ)(v:ℕ→ℚ)(l:ℕ):ℚ:=∑n∈range (l+1),anti a l n*v n
def factor (b l:ℕ):ℚ:=let B:=BQ b;let a:=aQ b;B*R l a^2/(f l*R (2*l) (2*B))
theorem sgn (l n:ℕ)(h:n≤l):(-1:ℚ)^(l-n)=(-1:ℚ)^l*(-1:ℚ)^n:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,pow_add];ring_nf <;>simp
theorem term (b l n:ℕ)(hn:n≤l):anti (aQ b) l n*U b n=
    factor b l*((-1:ℚ)^(l-n)*(l.choose n:ℚ)*R l (2*BQ b+n)/(BQ b+n)):=by
  have hA:0<aQ b:=by unfold aQ;positivity
  have hB:0<BQ b:=by unfold BQ;positivity
  have a:(aQ b)=BQ b+1/2:=by unfold BQ aQ;ring
  have s:=addR (aQ b) n (l-n)
  rw [Nat.add_sub_of_le hn] at s
  have g:=addR (2*BQ b) n l
  have t:=addR (2*BQ b) (n+l) (l-n)
  rw [show n+l+(l-n)=2*l by omega] at t
  rw [g] at t
  have b1:2*aQ b+l+n-1=2*BQ b+(n+l:ℕ):=by rw [a];push_cast;ring
  unfold anti U factor;dsimp only
  rw [b1,Nat.cast_choose ℚ hn,show (l.factorial:ℚ)=f l by rfl,show (n.factorial:ℚ)=f n by rfl,
    show ((l-n).factorial:ℚ)=f (l-n) by rfl,s,t]
  field_simp [MellinEvenKKR4Sum.fp,(rp (show 0<2*BQ b by positivity) n).ne',
    (rp (show 0<2*BQ b+n by positivity) l).ne',
    (rp (show 0<2*BQ b+((n+l:ℕ):ℚ) by positivity) (l-n)).ne'] <;>ring_nf
  all_goals field_simp (disch:=first | positivity | exact (MellinEvenKKR4Sum.fp _).ne') <;>ring
def poly (B:ℚ):ℕ→ℚ[X]
  | 0=>0
  | l+1=>C (R l B)+(X+C (2*B+l))*poly B l
theorem deg (B:ℚ)(l:ℕ):(poly B (l+1)).natDegree≤l:=by
  induction l with
  | zero=>simp [poly]
  | succ l ih=>
    rw [poly];apply natDegree_add_le_of_degree_le
    · simp
    · have p:(X+C (2*B+(l+1:ℕ):ℚ)).natDegree≤1:=by compute_degree
      exact natDegree_mul_le.trans (by omega)
theorem divide (B x:ℚ)(l:ℕ):R l (2*B+x)=R l B+(x+B)*(poly B l).eval x:=by
  induction l with
  | zero=>simp [R,poly]
  | succ l ih=>rw [R,R,poly,ih];simp only [eval_add,eval_mul,eval_X,eval_C];ring
def divRec (B:ℚ)(k:ℕ):ℕ→ℚ:=fun n=>(R (k+1) (B+n))⁻¹
theorem fd {B:ℚ}(h:0<B)(k:ℕ):fwdDiff (1:ℕ) (divRec B k)=(-(k:ℚ)-1) • divRec B (k+1):=by
  funext n;unfold fwdDiff divRec;simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  have p:0<B+n:=by positivity
  have e:R (k+1) (B+n+1)=R (k+1+1) (B+n)/(B+n):=by
    apply (eq_div_iff p.ne').2;rw [oneR (B+n) (k+1)];ring
  rw [show B+(n+1)=B+n+1 by ring,e,show R (k+1+1) (B+n)=(B+n+(k+1:ℕ))*R (k+1) (B+n) from rfl]
  field_simp [(rp p (k+1)).ne',show B+n+(k+1:ℕ)≠0 by positivity] <;>push_cast <;>ring
theorem reciprocal (B:ℚ)(h:0<B)(l:ℕ):
    (∑n∈range (l+1),(-1:ℚ)^(l-n)*(l.choose n:ℚ)/(B+n))=(-1:ℚ)^l*f l/R (l+1) B:=by
  have diff (k:ℕ):(fwdDiff (1:ℕ))^[k] (divRec B 0)=((-1:ℚ)^k*f k) • divRec B k:=by
    induction k with
    | zero=>simp [f,Nat.factorial]
    | succ k ih=>rw [Function.iterate_succ_apply',ih,fwdDiff_const_smul,fd h,smul_smul,pow_succ,MellinKKPhaseGrowth.fs];congr 1;ring
  have q:=congrFun (diff l) 0;rw [fwdDiff_iter_eq_sum_shift] at q
  simp only [nsmul_one,zero_add,Pi.smul_apply,smul_eq_mul,divRec,R,Nat.cast_zero,add_zero,add_zero,one_mul,mul_one,
    zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] at q
  simpa only [div_eq_mul_inv,R] using q
theorem invert (b l:ℕ):inv (aQ b) (U b) l=(-1:ℚ)^l*R l (aQ b)^2*BQ b/(R (2*l) (2*BQ b)*(BQ b+l)):=by
  have Bp:0<BQ b:=by unfold BQ;positivity
  have z:(∑n∈range (l+1),(-1:ℚ)^(l-n)*(l.choose n:ℚ)*(poly (BQ b) l).eval (n:ℚ))=0:=by
    cases l with
    | zero=>simp [poly]
    | succ l=>
      have e:=MellinEvenKKOrthogonal.difference (poly (BQ b) (l+1)) (l+1) ((deg _ l).trans_lt (by omega))
      calc
        _=(-1:ℚ)^(l+1)*∑n∈range (l+1+1),(-1:ℚ)^n*((l+1).choose n:ℚ)*(poly (BQ b) (l+1)).eval (n:ℚ):=by
          rw [mul_sum];apply sum_congr rfl;intro n hn;rw [sgn (l+1) n (by have :=mem_range.mp hn;omega)];ring
        _=0:=by rw [e,mul_zero]
  have value (n:ℕ):R l (2*BQ b+n)/(BQ b+n)=(poly (BQ b) l).eval (n:ℚ)+R l (BQ b)/(BQ b+n):=by
    rw [divide];field_simp (disch:=positivity);ring
  have h (n:ℕ)(hn:n∈range (l+1)):anti (aQ b) l n*U b n=factor b l*
      (((-1:ℚ)^(l-n)*(l.choose n:ℚ)*(poly (BQ b) l).eval (n:ℚ))+R l (BQ b)*((-1:ℚ)^(l-n)*(l.choose n:ℚ)/(BQ b+n))):=by
    rw [term _ _ _ (by have :=mem_range.mp hn;omega),mul_div_assoc,value];ring
  unfold inv;rw [sum_congr rfl h,←mul_sum,sum_add_distrib,←mul_sum,z,zero_add,reciprocal (BQ b) Bp,show R (l+1) (BQ b)=(BQ b+l)*R l (BQ b) from rfl]
  unfold factor;field_simp [(MellinEvenKKR4Sum.fp _).ne',(rp Bp _).ne',(rp (show 0<2*BQ b by positivity) _).ne',show BQ b+l≠0 by positivity] <;>ring
theorem double (x:ℚ)(n:ℕ):R (2*n) (2*x)=4^n*R n x*R n (x+1/2):=by
  induction n with
  | zero=>simp [R]
  | succ n ih=>rw [show 2*(n+1)=2*n+1+1 by omega,R,R,ih,R,R,pow_succ];push_cast;ring
theorem simple (b l:ℕ):inv (aQ b) (side false b) l=(-1:ℚ)^l*R l (aQ b)/(4^l*R l (BQ b+1)):=by
  rw [show side false b=U b by funext n;exact someSide b n,invert,double,show BQ b+1/2=aQ b by unfold aQ BQ;ring]
  have h:0<BQ b:=by unfold BQ;positivity
  have a:0<aQ b:=by unfold aQ;positivity
  have t:=oneR (BQ b) l;rw [show R (l+1) (BQ b)=(BQ b+l)*R l (BQ b) from rfl] at t
  field_simp [(rp h _).ne',(rp a _).ne',(rp (show 0<BQ b+1 by positivity) _).ne',show BQ b+l≠0 by positivity] <;>
    linear_combination -t
#print axioms simple
end
end AdS4CFT3.MellinOddGravityThresholdU
