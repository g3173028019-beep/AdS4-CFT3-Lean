import AdS4CFT3.MellinOddGravitySecondMack
import AdS4CFT3.MellinOddGravitySecondSource
/-! # Reduced descendant matrix for the first two radial excitations
Analytic functions of the external charge, not tables of sampled OPE data. -/
namespace AdS4CFT3.MellinOddGravitySecondBlocks
open Finset
open MellinOddGravityFirstExcited (p)
open MellinOddGravityJetQ (R)
open MellinOddGravityBlock (A delta T ch block head scale)
open MellinOddGravityFirstMack (val₀ val₂ quadratic)
open MellinOddGravitySecondMack
open MellinEvenKKMackQ (value)
open MellinOddGravityMackIntegral (mesh moment node)
open MellinEvenKKR4Sum (f)
open MellinTwistFourOPE (hf)
noncomputable section
def W (t:ℚ)(j:ℕ):ℚ:=let l:ℚ:=j
  128*(t+1)*(t-1)*(t+2*l)*(t+2*l+2)/(3*(t+2)*t*(t+2*l+1)*(t+2*l+3))
def hr (p:ℚ)(i j:ℕ):ℚ:=hf j*W (p+2*i) j/(4^(2*i+j)*f j*W p 0)
def θ (p:ℚ)(i:ℕ):ℚ:=(p+4)/2+i
def mag (a:ℚ)(J d:ℕ):ℚ:=let D:=2*a+J
  R J (D-1)*R (2*J) (2*a)*(R d a)^4/(2^J*f d*R d (D-1/2)*R (2*d) (2*a)*(R J a)^4)
def evalP (a:ℚ)(J d:ℕ)(v:ℚ):ℚ:=match J,d with
  | 0,_=>1
  | 2,0=>P20 a v
  | 2,1=>quadratic a v
  | 2,2=>P22 a v
  | 4,1=>P41 a v
  | 4,2=>P42 a v
  | _,_=>value (3/2) (3/2-(2*a+J)) (2*(a+d)) v J
theorem eval_eq {a:ℚ}(ha:2<a)(J d:ℕ)(v:ℚ):value (3/2) (3/2-(2*a+J)) (2*(a+d)) v J=evalP a J d v:=by
  unfold evalP;split
  · exact val₀ .. 
  · simpa only [Nat.cast_zero,Nat.cast_ofNat,add_zero] using (lo₂ ha v)
  · simpa only [Nat.cast_one,Nat.cast_ofNat] using (val₂ (by linarith:1<a) v)
  · simpa only [Nat.cast_ofNat] using (hi₂ ha v)
  · simpa only [Nat.cast_one,Nat.cast_ofNat] using (lo₄ ha v)
  · simpa only [Nat.cast_ofNat] using (hi₄ ha v)
  · rfl
def bb (p:ℚ)(i J d n:ℕ):ℚ:=let a:=θ p i
  hr p i J*mag a J d*mesh (a+d) (fun k=>evalP a J d (-(a+d)/2-k)) J n
theorem rel_head (b i j:ℕ):head b i j=head b 0 0*hr (p b) i j:=by
  have chv (i j:ℕ):ch b i j=W (p b+2*i) j:=by unfold W ch T p;push_cast <;>rfl
  have pos:1<p b:=by unfold p;linarith [Nat.cast_nonneg (α:=ℚ) b]
  have w:0<W (p b) 0:=by
    have z:0<p b:=by linarith
    have t:0<p b-1:=by linarith
    unfold W;dsimp only;norm_num only [Nat.cast_zero,mul_zero,add_zero];positivity
  have pw:(4:ℚ)^(delta b i j)=4^(delta b 0 0)*4^(2*i+j):=by rw [←pow_add];congr 1;unfold delta T;omega
  unfold head hr;rw [chv,chv,pw];simp only [Nat.cast_zero,mul_zero,add_zero,show f 0=1 by decide,show hf 0=1 by norm_num [hf,Nat.doubleFactorial],one_mul,mul_one]
  field_simp [w.ne'] <;>ring
theorem aeq (b i:ℕ):A b i=θ (p b) i:=by unfold A T θ p;push_cast;ring
theorem be (b i J d n:ℕ):block b i J d n=head b 0 0*bb (p b) i J d n:=by
  have ap:2<A b i:=by unfold A T;push_cast;linarith [Nat.cast_nonneg (α:=ℚ) b,Nat.cast_nonneg (α:=ℚ) i]
  have di:(delta b i J:ℚ)=2*A b i+J:=by unfold delta A;push_cast;ring
  unfold block scale bb mag;dsimp only
  rw [←aeq,di,rel_head b i J]
  have e:node (A b i+d) (3/2) (3/2-(2*A b i+J)) (2*(A b i+d)) J=fun k:ℕ=>evalP (A b i) J d (-(A b i+d)/2-k):=by
    funext k;exact eval_eq ap J d _
  rw [e];ring
set_option maxHeartbeats 3600000
macro "reduce_blocks" : tactic =>`(tactic|
  (norm_num [bb,θ,hr,W,mag,mesh,evalP,P20,P22,P41,P42,quadratic,MellinEvenKKNewton.newton,moment,R,
     Finset.sum_range_succ,Nat.choose,Nat.factorial,hf,f,Nat.doubleFactorial]
   field_simp (disch:=first | positivity | linarith) <;>ring
   all_goals field_simp (disch:=first | positivity | linarith) <;>ring))
def B0020 (p:ℚ):ℚ:=(p + 4)^3*(p + 6)^3/(128*(p + 5)*(p + 7)*(2*p + 7)*(2*p + 9))
theorem b0020 {p:ℚ}(h:1<p):bb p 0 0 2 0=B0020 p:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ p=t+1:=⟨p-1,by linarith,by ring⟩
  unfold B0020;reduce_blocks
def B0220 (p:ℚ):ℚ:=-(p + 1)*(p + 3)*(p + 6)^2*(p^3 + 18*p^2 + 102*p + 186)/(256*p*(p + 2)*(p + 5)*(p + 7)*(p + 9)*(2*p + 11))
theorem b0220 {p:ℚ}(h:1<p):bb p 0 2 2 0=B0220 p:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ p=t+1:=⟨p-1,by linarith,by ring⟩
  unfold B0220;reduce_blocks
def B0420 (p:ℚ):ℚ:=3*(p + 1)*(p + 3)*(p + 8)*(p + 10)/(2048*p*(p + 2)*(p + 9)*(p + 11))
theorem b0420 {p:ℚ}(h:1<p):bb p 0 4 2 0=B0420 p:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ p=t+1:=⟨p-1,by linarith,by ring⟩
  unfold B0420;reduce_blocks
def B1010 (p:ℚ):ℚ:=(p + 1)*(p + 3)*(p + 6)^3/(128*(p - 1)*(p + 5)*(p + 7)*(2*p + 11))
theorem b1010 {p:ℚ}(h:1<p):bb p 1 0 1 0=B1010 p:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ p=t+1:=⟨p-1,by linarith,by ring⟩
  unfold B1010;reduce_blocks
def B1210 (p:ℚ):ℚ:=-(p + 1)*(p + 3)^2*(p + 6)*(p + 8)/(512*(p - 1)*(p + 2)*(p + 4)*(p + 7)*(p + 9))
theorem b1210 {p:ℚ}(h:1<p):bb p 1 2 1 0=B1210 p:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ p=t+1:=⟨p-1,by linarith,by ring⟩
  unfold B1210;reduce_blocks
def B0012 (p:ℚ):ℚ:=(p + 4)^3*(p + 6)*(p + 8)^2/(256*(p + 5)*(p + 7)*(2*p + 7))
theorem b0012 {p:ℚ}(h:1<p):bb p 0 0 1 2=B0012 p:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ p=t+1:=⟨p-1,by linarith,by ring⟩
  unfold B0012;reduce_blocks
def B0212 (p:ℚ):ℚ:=-(p + 1)*(p + 3)*(p + 4)*(p + 6)^3*(p + 8)^2/(512*p*(p + 2)*(p + 5)*(p + 7)*(p + 9)*(2*p + 11))
theorem b0212 {p:ℚ}(h:1<p):bb p 0 2 1 2=B0212 p:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ p=t+1:=⟨p-1,by linarith,by ring⟩
  unfold B0212;reduce_blocks
def B0412 (p:ℚ):ℚ:=-15*(p + 1)*(p + 3)*(p + 8)*(p + 10)/(4096*p*(p + 2)*(p + 9)*(p + 11))
theorem b0412 {p:ℚ}(h:1<p):bb p 0 4 1 2=B0412 p:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ p=t+1:=⟨p-1,by linarith,by ring⟩
  unfold B0412;reduce_blocks
def B1002 (p:ℚ):ℚ:=(p + 1)*(p + 3)*(p + 6)*(p + 8)^2/(512*(p - 1)*(p + 5)*(p + 7))
theorem b1002 {p:ℚ}(h:1<p):bb p 1 0 0 2=B1002 p:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ p=t+1:=⟨p-1,by linarith,by ring⟩
  unfold B1002;reduce_blocks
def B0004 (p:ℚ):ℚ:=(p + 4)*(p + 6)*(p + 8)^2*(p + 10)^2/(6144*(p + 5)*(p + 7))
theorem b0004 {p:ℚ}(h:1<p):bb p 0 0 0 4=B0004 p:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ p=t+1:=⟨p-1,by linarith,by ring⟩
  unfold B0004;reduce_blocks
def B0204 (p:ℚ):ℚ:=3*(p + 1)*(p + 3)*(p + 4)*(p + 6)*(p + 8)*(p + 10)^2/(4096*p*(p + 2)*(p + 5)*(p + 7)*(p + 9))
theorem b0204 {p:ℚ}(h:1<p):bb p 0 2 0 4=B0204 p:=by
  obtain ⟨t,ht,rfl⟩:∃t:ℚ,0<t ∧ p=t+1:=⟨p-1,by linarith,by ring⟩
  unfold B0204;reduce_blocks
#print axioms be
#print axioms b0420
end
end AdS4CFT3.MellinOddGravitySecondBlocks
