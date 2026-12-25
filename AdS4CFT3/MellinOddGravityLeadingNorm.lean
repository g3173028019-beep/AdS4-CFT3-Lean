import AdS4CFT3.MellinOddGravityCollinear
import AdS4CFT3.MellinOddGravityBlock
/-! # Closed absolute diagonal Einstein OPE at arbitrary odd charge and spin

The [0040] collinear normalization converts the physical projected
weight into a rational ratio of shifted Pochhammers.  The elementary
symmetric shift identities below retain the absolute tensor coefficient. -/
namespace AdS4CFT3.MellinOddGravityLeadingNorm
open Finset
open MellinOddGravityJetQ (R aQ)
open MellinOddGravityThresholdU (BQ addR rp)
open MellinOddGravityBlock (head)
open MellinEvenKKR4Sum (f)
open MellinTwistFourOPE (hf)
noncomputable section
def z (b:ℕ):ℚ:=b+3/2
def rel (b j:ℕ):ℚ:=f j*R j (z b)/(hf j*R j (z b+1/2))
def C (b j:ℕ):ℚ:=(-1)^(b+3)*16*2^(2*b+3)*(2*(b:ℚ)+3)^2*R (b+1) (j+1/2)/R (b+1) (j+1)
theorem r2 {x:ℚ}(hx:0<x)(j:ℕ):R j (x+2)=R j x*((x+j)*(x+j+1))/(x*(x+1)):=by
  have v:=addR x 2 j;rw [show 2+j=j+2 by omega,addR] at v
  norm_num only [R,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,add_zero,mul_one] at v
  apply (eq_div_iff (by positivity)).2;linear_combination -v
theorem heads (b j:ℕ):head b 0 j*rel b j=head b 0 0*(R j (aQ b)/(4^j*R j (BQ b+1))):=by
  have pos:0<z b:=by unfold z;positivity
  have p:MellinOddGravityBlock.T b 0=2*b+3:=by unfold MellinOddGravityBlock.T;omega
  have a:((2*b+3:ℕ):ℚ)=2*z b:=by unfold z;push_cast;ring
  have A:aQ b=z b+2:=by unfold aQ z;ring
  have B:BQ b+1=(z b+1/2)+2:=by unfold BQ z;ring
  have pw:((4:ℚ)^(MellinOddGravityBlock.delta b 0 j))=4^(2*b+7)*4^j:=by unfold MellinOddGravityBlock.delta;rw [p,show 2*b+3+4+j=2*b+7+j by omega,pow_add]
  have pw0:=show (4:ℚ)^(MellinOddGravityBlock.delta b 0 0)=4^(2*b+7) by rw [show MellinOddGravityBlock.delta b 0 0=2*b+7 by unfold MellinOddGravityBlock.delta;rw [p]]
  unfold head MellinOddGravityBlock.ch rel;dsimp only
  rw [pw,pw0,p,a,A,B,r2 pos,r2 (show 0<z b+1/2 by positivity)]
  norm_num only [show hf 0=1 by norm_num [hf,Nat.doubleFactorial],show f 0=1 by decide,Nat.cast_zero,mul_zero,add_zero,one_mul,mul_one]
  have jj:0<(hf j):=MellinEvenKKR4Sum.hp j
  have Z:0<2*z b-1:=by unfold z;linarith [Nat.cast_nonneg (α:=ℚ) b]
  field_simp (disch:=first | positivity | exact (MellinEvenKKR4Sum.fp _).ne' |
    exact (rp (show 0<z b+1/2 by positivity) j).ne' ) <;>ring_nf
  all_goals field_simp (disch:=first | positivity | exact (rp (show 0<z b+1/2 by positivity) j).ne') <;>ring
theorem fR (j:ℕ):R j (1:ℚ)=f j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [R,ih,MellinKKPhaseGrowth.fs];ring
theorem hR (j:ℕ):R j (1/2:ℚ)=hf j:=by
  induction j with
  | zero=>norm_num [R,hf,Nat.doubleFactorial]
  | succ j ih=>rw [R,ih,MellinDescendantWeights.hf_succ];ring
theorem commute (x:ℚ)(b j:ℕ):R b x*R j (x+b)=R j x*R b (x+j):=by rw [←addR,←addR,add_comm b j]
theorem absolute (b j:ℕ):MellinOddGravityThreshold.G b*(rel b j:ℝ)=(C b j:ℝ):=by
  have H:=commute (1/2) (b+1) j;have F:=commute (1:ℚ) (b+1) j
  rw [hR,hR,show 1/2+((b+1:ℕ):ℚ)=z b by unfold z;push_cast;ring,add_comm (1/2:ℚ) j] at H
  rw [fR,fR,show 1+((b+1:ℕ):ℚ)=z b+1/2 by unfold z;push_cast;ring,add_comm (1:ℚ) j] at F
  have q:hf (b+1)/f (b+1)*rel b j=R (b+1) (j+1/2)/R (b+1) (j+1):=by
    unfold rel
    rw [div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (MellinEvenKKR4Sum.fp _).ne' (mul_ne_zero (MellinEvenKKR4Sum.hp _).ne'
      (rp (show 0<z b+1/2 by unfold z;positivity) j).ne')) (rp (show 0<(j:ℚ)+1 by positivity) (b+1)).ne').2
    linear_combination (f j*R (b+1) (j+1))*H-(hf j*R (b+1) (j+1/2))*F
  have r:=congrArg (fun x:ℚ=>(x:ℝ)) q;push_cast at r
  rw [MellinOddGravityThreshold.rational];unfold C MellinOddKKThreshold.sgn MellinOddKKR4.o;push_cast
  linear_combination ((-1:ℝ)^(b+3)*16*2^(2*b+3)*(2*b+3)^2)*r
#print axioms heads
#print axioms absolute
end
end AdS4CFT3.MellinOddGravityLeadingNorm
