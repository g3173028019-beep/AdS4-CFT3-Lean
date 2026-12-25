import AdS4CFT3.MellinOddGravityMackIntegral
/-! # Full odd-twist physical [0040] block and descendant matrix

The numerical matrix is not a free triangular array: every entry is
computed from the actual degree-J Mack polynomial, arbitrary-spin
Newton/Barnes integration, and the 3D scalar-external conformal
residue normalization. A long superblock contributes one [0040]
ordinary primary with dimension T+4+J and the displayed SO(8) weight.
Unlike the even logarithmic insertion, no extra factor 1/2 occurs. -/
namespace AdS4CFT3.MellinOddGravityBlock
open Real
open MellinOddGravityJetQ (R castR)
open MellinOddGravityMackIntegral (base mesh node kernel)
open MellinOddKKThreshold (positive_shift)
open MellinEvenKKR4Sum (f)
noncomputable section
def T (b i:ℕ):ℕ:=2*b+3+2*i
def delta (b i J:ℕ):ℕ:=T b i+4+J
def A (b i:ℕ):ℚ:=((T b i:ℚ)+4)/2
def ch (b i J:ℕ):ℚ:=let t:ℚ:=T b i;let l:ℚ:=J
  128*(t+1)*(t-1)*(t+2*l)*(t+2*l+2)/(3*(t+2)*t*(t+2*l+1)*(t+2*l+3))
def head (b i J:ℕ):ℚ:=MellinTwistFourOPE.hf J*ch b i J/(4^(delta b i J)*f J)
def scale (b i J d:ℕ):ℚ:=let a:=A b i;let D:ℚ:=delta b i J
  head b i J*R J (D-1)*R (2*J) (2*a)*(R d a)^4/
   (2^J*f d*R d (D-1/2)*R (2*d) (2*a)*(R J a)^4)
def block (b i J d n:ℕ):ℚ:=let a:=A b i+d;let D:ℚ:=delta b i J
  scale b i J d*mesh a (node a (3/2) (3/2-D) (2*a) J) J n
def pref (b i J d:ℕ):ℝ:=let delta':=delta b i J;let a:ℝ:=A b i
  (head b i J:ℝ)*Gamma (delta'+(J:ℝ))*MellinOddKKSource.rising J (delta'-1)/
   (2^J*Gamma (a+J)^4*(d.factorial:ℝ)*MellinOddKKSource.rising d (delta'-1/2))
def actual (b i J d n:ℕ):ℂ:=let a:=A b i+d;let D:ℚ:=delta b i J
  (pref b i J d:ℂ)*BarnesFirst.B (kernel a (MellinEvenKKMack.descendant (3/2) D J d) n)
theorem Aa (b i:ℕ):0<(A b i:ℝ):=by unfold A T;push_cast;positivity
theorem Di (b i J:ℕ):(delta b i J:ℝ)=2*(A b i:ℝ)+J:=by unfold delta A;push_cast;ring
theorem fa (b i J d:ℕ):pref b i J d*base (A b i+d)=(scale b i J d:ℝ):=by
  have h:=Aa b i;have h2:0<2*(A b i:ℝ):=by positivity
  have g:=Gamma_pos_of_pos h;have g2:=Gamma_pos_of_pos h2
  unfold pref base scale;dsimp only;push_cast
  simp only [castR,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div,Rat.cast_natCast]
  rw [show (f d:ℝ)=(d.factorial:ℝ) by rfl,show (delta b i J:ℝ)+J=2*(A b i:ℝ)+((2*J:ℕ):ℝ) by rw [Di];push_cast;ring,
    show 2*((A b i:ℝ)+d)=2*(A b i:ℝ)+((2*d:ℕ):ℝ) by push_cast;ring,
    positive_shift h2 (2*J),positive_shift h2 (2*d),positive_shift h d,positive_shift h J]
  field_simp [g.ne',g2.ne'] <;>ring
theorem measured (b i J d n:ℕ):actual b i J d n=(block b i J d n:ℂ):=by
  have h:0<A b i+d:=by
    have p:A b i>0:=by exact_mod_cast Aa b i
    positivity
  unfold actual block;dsimp only
  have p:MellinEvenKKMack.descendant (3/2) (delta b i J) J d=
      MellinEvenKKMack.mack ((3/2:ℚ):ℂ) ((3/2-(delta b i J:ℚ):ℚ):ℂ) ((2*(A b i+d):ℚ):ℂ) J:=by
    unfold MellinEvenKKMack.descendant
    push_cast;congr 1;unfold delta A;push_cast;ring
  push_cast
  rw [p,MellinOddGravityMackIntegral.mack h (3/2) (3/2-delta b i J) (2*(A b i+d)) J n]
  have q:=congrArg (fun x:ℝ=>(x:ℂ)) (fa b i J d)
  push_cast at q ⊢;rw [←mul_assoc,q]
theorem head_pos (b i J:ℕ):0<(head b i J:ℝ):=by
  have t:1<(T b i:ℝ):=by unfold T;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) i]
  have q:0<(f J:ℝ):=by exact_mod_cast MellinEvenKKR4Sum.fp J
  have h:=MellinProtectedTower.hf_pos J
  unfold head ch;push_cast;positivity
theorem zero_head (b:ℕ):(head b 0 0:ℝ)=MellinOddKKThreshold.W b:=by
  have t:1<(T b 0:ℝ):=by unfold T;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) b]
  unfold head ch MellinOddKKThreshold.W;dsimp only;push_cast
  rw [show (f 0:ℝ)=1 by rfl,show (MellinTwistFourOPE.hf 0:ℝ)=1 by norm_num [MellinTwistFourOPE.hf,Nat.doubleFactorial]]
  have s:(T b 0:ℝ)=MellinOddKKR4.o b:=by unfold T MellinOddKKR4.o;push_cast;ring
  rw [←s,show delta b 0 0=2*b+7 by unfold delta T;omega]
  field_simp (disch:=positivity) <;>ring
#print axioms measured
end
end AdS4CFT3.MellinOddGravityBlock
