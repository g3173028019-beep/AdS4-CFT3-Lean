import AdS4CFT3.MellinOddGravitySecondBlocks
/-! # Analytic second radial Einstein scalar and first spin-two excitation at all odd KK charges
The five earlier-shell descendants for the new scalar include a genuine spin-four trace.
An explicit finite conformal/Mellin calculation, not interpolation in p, fixes the entire
odd-charge family in the independently established absolute threshold normalization. -/
namespace AdS4CFT3.MellinOddGravitySecondExcited
open Finset
open MellinOddGravitySpectrum (solve coefficient)
open MellinOddGravityBlock (head)
open MellinOddGravitySecondBlocks
open MellinOddGravitySecondSource (q₀₄ q₁₂ q₂₀ row04 row12 row20)
open MellinOddGravityJetQ (Q)
open MellinOddGravityFirstExcited (p)
open MellinEvenKKR4Sum (f)
open MellinTwistFourOPE (hf)
noncomputable section
def s02 (p:ℚ):ℚ:=8*p*(p+2)/(3*(p+1)*(p+3))
def s04 (p:ℚ):ℚ:=128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7))
def s10 (p:ℚ):ℚ:=2*(p-1)*(p+2)*(3*p+10)/(3*(p+1)*(2*p+7))
def s12 (p:ℚ):ℚ:=16*(p-1)*(p+2)^2*(p+4)*(7*p+38)/(21*(p+1)*(p+3)*(p+5)*(2*p+11))
def s20 (p:ℚ):ℚ:=2*(p-1)*(p+2)*(3*p+14)*(5*p^2+40*p+72)/(15*(p+3)*(2*p+9)*(2*p+11))
theorem pp (b:ℕ):1<p b:=by unfold p;linarith [Nat.cast_nonneg (α:=ℚ) b]
theorem relative (b q l:ℕ):solve b q l=
    (Q b q (2*l)-
    (∑i:Fin q,∑j:Fin (l+(q-i.val)+1),solve b i j*bb (p b) i (2*j) (q-i) (2*l))-
    (∑j:Fin l,solve b q j*bb (p b) q (2*j) 0 (2*l)))/hr (p b) q (2*l):=by
  have dist (x y:ℚ):x*(head b 0 0*y)=head b 0 0*(x*y):=by ring
  rw [solve,rel_head b q (2*l)]
  simp only [be,dist,←Finset.mul_sum]
  field_simp [MellinOddGravityFirstExcited.hp] <;>ring
set_option maxHeartbeats 2400000
macro "reduce_primary" : tactic =>`(tactic|
  (norm_num [B0020,B0220,B0420,B1010,B1210,B0012,B0212,B0412,B1002,B0004,B0204,
     q₀₄,q₁₂,q₂₀,s02,s04,s10,s12,s20,hr,W,f,hf,Nat.factorial,Nat.doubleFactorial]
   field_simp (disch:=first | positivity | linarith) <;>ring
   all_goals field_simp (disch:=first | positivity | linarith) <;>ring))
theorem th2 (b:ℕ):solve b 0 1=s02 (p b):=by
  have e:=MellinOddGravityFirstExcited.two b
  rw [rel_head b 0 2] at e
  have u:solve b 0 1*hr (p b) 0 2=MellinOddGravityFirstExcited.s₂ b:=by
    apply mul_left_cancel₀ (MellinOddGravityFirstExcited.hp b 0 0);linear_combination e
  have nz:0<hr (p b) 0 2:=by
    have e:=rel_head b 0 2;have h:0<head b 0 2:=by exact_mod_cast MellinOddGravityBlock.head_pos b 0 2
    have h0:0<head b 0 0:=by exact_mod_cast MellinOddGravityBlock.head_pos b 0 0
    rw [e] at h;exact (mul_pos_iff_of_pos_left h0).mp h
  rw [←eq_div_iff nz.ne'] at u;rw [u]
  unfold MellinOddGravityFirstExcited.s₂ MellinOddGravityJetQ.aQ MellinOddGravityThresholdU.BQ p
  norm_num [s02,hr,W,f,hf,Nat.factorial,Nat.doubleFactorial,MellinOddGravityJetQ.R]
  field_simp (disch:=positivity) <;>ring
  all_goals field_simp (disch:=positivity) <;>ring
theorem th4 (b:ℕ):solve b 0 2=s04 (p b):=by
  rw [relative];simp only [Fin.sum_univ_zero,sub_zero,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,Nat.mul_zero,
    Nat.mul_one,Nat.reduceMul,row04,MellinOddGravityFirstExcited.zero,th2,b0004 (pp b),b0204 (pp b)]
  generalize eq:p b=t
  obtain ⟨u,hu,rfl⟩:∃u:ℚ,0<u ∧ t=u+1:=⟨t-1,by linarith [pp b],by ring⟩
  reduce_primary
theorem ex12 (b:ℕ):solve b 1 1=s12 (p b):=by
  rw [relative]
  simp only [Fin.sum_univ_one,Fin.val_zero,Nat.sub_zero]
  change (Q b 1 2-(∑j:Fin 3,solve b 0 j*bb (p b) 0 (2*j) 1 2)-
        solve b 1 0*bb (p b) 1 0 0 2)/hr (p b) 1 2=_
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_succ,Nat.reduceAdd,Nat.reduceMul,row12,MellinOddGravityFirstExcited.zero,
    th2,th4,MellinOddGravityFirstExcited.rational,b0012 (pp b),b0212 (pp b),b0412 (pp b),b1002 (pp b)]
  change (q₁₂ (p b) - (1*B0012 (p b)+(s02 (p b)*B0212 (p b)+s04 (p b)*B0412 (p b)))-s10 (p b)*B1002 (p b))/hr (p b) 1 2=_
  generalize eq:p b=t
  obtain ⟨u,hu,rfl⟩:∃u:ℚ,0<u ∧ t=u+1:=⟨t-1,by linarith [pp b],by ring⟩
  reduce_primary
theorem ex20 (b:ℕ):solve b 2 0=s20 (p b):=by
  rw [relative];simp only [Fin.sum_univ_zero,sub_zero,Fin.sum_univ_two,Fin.val_zero,Fin.val_one]
  change (Q b 2 0-((∑j:Fin 3,solve b 0 j*bb (p b) 0 (2*j) 2 0)+
       (∑j:Fin 2,solve b 1 j*bb (p b) 1 (2*j) 1 0)))/hr (p b) 2 0=_
  rw [Fin.sum_univ_succ (f:=fun j:Fin 3=>_),Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_succ,Nat.reduceAdd,Nat.reduceMul,row20,MellinOddGravityFirstExcited.zero,
    th2,th4,MellinOddGravityFirstExcited.rational,ex12,b0020 (pp b),b0220 (pp b),b0420 (pp b),b1010 (pp b),b1210 (pp b)]
  change (q₂₀ (p b) - ((1*B0020 (p b)+(s02 (p b)*B0220 (p b)+s04 (p b)*B0420 (p b)))+
      (s10 (p b)*B1010 (p b)+s12 (p b)*B1210 (p b))))/hr (p b) 2 0=_
  generalize eq:p b=t
  obtain ⟨u,hu,rfl⟩:∃u:ℚ,0<u ∧ t=u+1:=⟨t-1,by linarith [pp b],by ring⟩
  reduce_primary
theorem two_primary (b:ℕ):coefficient b 2 0=MellinOddGravityThreshold.G b*(s20 (p b):ℝ) ∧
    coefficient b 1 1=MellinOddGravityThreshold.G b*(s12 (p b):ℝ):=by
  unfold coefficient;rw [ex20,ex12];exact ⟨rfl,rfl⟩
#print axioms two_primary
end
end AdS4CFT3.MellinOddGravitySecondExcited
