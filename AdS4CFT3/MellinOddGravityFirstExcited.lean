import AdS4CFT3.MellinOddGravityPositiveJets
import AdS4CFT3.MellinOddGravityFirstMack
import AdS4CFT3.MellinOddGravitySpectrum
/-! # Closed first radially excited unprotected scalar at every odd KK charge

This is the primary coefficient after subtracting both a scalar descendant
and a genuine spin-two descendant, not merely a positive Mellin source.
No scalar OPE data or fitting input is used. For p=2b+3 the ratio
to the previously derived scalar threshold is
2(p-1)(p+2)(3p+10)/[3(p+1)(2p+7)]. -/
namespace AdS4CFT3.MellinOddGravityFirstExcited
open Finset
open MellinOddGravityJetQ (Q R aQ)
open MellinOddGravityThresholdU (BQ)
open MellinOddGravityBlock (head block A)
open MellinOddGravitySpectrum (coefficient solve Expansion)
open MellinOddGravityFirstMack (pref₀)
open MellinEvenKKR4Sum (f)
noncomputable section
def p (b:ℕ):ℚ:=2*b+3
def shift (b:ℕ):ℚ:=2*(p b-1)*(p b+2)*(3*p b+10)/(3*(p b+1)*(2*p b+7))
def s₂ (b:ℕ):ℚ:=R 2 (aQ b)/(16*R 2 (BQ b+1))
def q₁ (b:ℕ):ℚ:=(1/(4*(BQ b+2))+BQ b^2/(BQ b+1))/4
theorem an (b:ℕ):A b 0=aQ b:=by unfold A MellinOddGravityBlock.T aQ;push_cast;ring
theorem amp (b:ℕ):MellinOddGravityPositiveJets.amp b 1=1/(4*f (b+2)):=by
  unfold MellinOddGravityPositiveJets.amp
  rw [show 2*b+2*1+5=(2*b+6)+1 by omega,MellinKKPhaseGrowth.fs (2*b+6)]
  norm_num [R,show f 1=1 by decide,aQ]
  field_simp (disch:=first | positivity | exact (MellinEvenKKR4Sum.fp _).ne') <;>ring
theorem radial (b:ℕ):Q b 1 0=q₁ b:=by
  have e:MellinOddGravityPositiveJets.side true b 1 0=MellinOddGravityPositiveJets.side false b 1 0:=by
    rw [MellinOddGravityPositiveJets.crossing]
    norm_num [MellinOddGravityJetCrossing.act,MellinOddGravityJetCrossing.w,R,show f 0=1 by decide]
  rw [MellinOddGravityPositiveJets.both,e,MellinOddGravityPositiveJets.unreflected]
  norm_num [Finset.sum_range_succ,MellinOddGravityPositiveJets.weight,amp,MellinOddGravityDisplacedPole.source,
    MellinOddGravityJetPoles.c,MellinOddGravityJetPoles.keep,MellinOddGravityJetPoles.lift,
    MellinOddGravityPositiveJets.X',BQ,R,show f 0=1 by decide,q₁]
  rw [show b+1+2=(b+2)+1 by omega,MellinKKPhaseGrowth.fs (b+2)]
  push_cast;field_simp (disch:=first | positivity | exact (MellinEvenKKR4Sum.fp _).ne') <;>ring
  all_goals field_simp (disch:=positivity) <;>ring
theorem threshold_zero (b:ℕ):Q b 0 0=1:=by
  rw [MellinOddGravityThresholdU.both,MellinOddGravityJetCrossing.crossing]
  simp only [MellinOddGravityJetCrossing.act,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    MellinOddGravityThresholdU.someSide]
  norm_num [MellinOddGravityJetCrossing.w,MellinOddGravityThresholdU.U,R,show f 0=1 by decide,BQ]
  positivity
theorem threshold_two (b:ℕ):Q b 0 2=R 2 (aQ b)^2/(R 2 (2*aQ b)*2)+s₂ b:=by
  rw [MellinOddGravityThresholdU.both,MellinOddGravityJetCrossing.crossing]
  simp only [MellinOddGravityJetCrossing.act,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    MellinOddGravityThresholdU.someSide]
  norm_num [MellinOddGravityJetCrossing.w,MellinOddGravityThresholdU.U,s₂,R,BQ,aQ,
    show f 0=1 by decide,show f 1=1 by decide,show f 2=2 by decide]
  field_simp (disch:=first | positivity | linarith [Nat.cast_nonneg (α:=ℚ) b]) <;>ring
theorem hp (b i j:ℕ):head b i j≠0:=by
  have q:0<head b i j:=by exact_mod_cast MellinOddGravityBlock.head_pos b i j
  exact q.ne'
theorem zero (b:ℕ):solve b 0 0=1:=by rw [solve,threshold_zero];simp [hp]
theorem two (b:ℕ):solve b 0 1*head b 0 2=head b 0 0*s₂ b:=by
  rw [solve]
  simp only [Fin.sum_univ_zero,Fin.sum_univ_one,Fin.val_zero,Nat.mul_zero,zero,one_mul,sub_zero,
    Nat.reduceMul,MellinOddGravityFirstMack.primary_scalar,an,threshold_two]
  norm_num only [Nat.factorial,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one]
  field_simp [hp] <;>ring
theorem heads (b:ℕ):head b 0 0/head b 1 0=16*(p b-1)*(p b+5)/((p b+1)*(p b+3)):=by
  have d:(4:ℚ)^(MellinOddGravityBlock.delta b 1 0)=4^(MellinOddGravityBlock.delta b 0 0)*16:=by
    rw [show MellinOddGravityBlock.delta b 1 0=MellinOddGravityBlock.delta b 0 0+2 by unfold MellinOddGravityBlock.delta MellinOddGravityBlock.T;omega,pow_add];norm_num
  unfold head;rw [d];unfold MellinOddGravityBlock.ch MellinOddGravityBlock.T p
  norm_num [show f 0=1 by decide,show MellinTwistFourOPE.hf 0=1 by norm_num [MellinTwistFourOPE.hf,Nat.doubleFactorial]]
  field_simp (disch:=first | positivity | linarith [Nat.cast_nonneg (α:=ℚ) b]) <;>ring
theorem rational (b:ℕ):solve b 1 0=shift b:=by
  have h:solve b 1 0=(head b 0 0*q₁ b-
       (head b 0 0*pref₀ (aQ b)-(4/3)*(head b 0 0*s₂ b)))/head b 1 0:=by
    rw [solve,radial]
    simp only [Fin.sum_univ_one,Fin.val_zero,Nat.sub_zero,Nat.zero_add,Fin.sum_univ_zero,sub_zero,
      ]
    change (head b 0 0*q₁ b-(∑k:Fin 2, solve b 0 k*block b 0 (2*k) 1 0))/head b 1 0=_
    rw [Fin.sum_univ_two];simp only [Fin.val_zero,Fin.val_one,Nat.mul_zero,Nat.reduceMul,zero,one_mul,
      MellinOddGravityFirstMack.spin₀,MellinOddGravityFirstMack.spin₂,an]
    rw [←two];ring
  rw [h,show (head b 0 0*q₁ b-(head b 0 0*pref₀ (aQ b)-(4/3)*(head b 0 0*s₂ b)))/head b 1 0=
      (head b 0 0/head b 1 0)*(q₁ b-pref₀ (aQ b)+(4/3)*s₂ b) by ring,heads]
  unfold q₁ pref₀ s₂ shift p aQ BQ;norm_num [R]
  field_simp (disch:=first | positivity | linarith [Nat.cast_nonneg (α:=ℚ) b]) <;>ring
theorem scalar (b:ℕ):coefficient b 1 0=MellinOddGravityThreshold.G b*(shift b:ℝ):=by
  unfold coefficient;rw [rational]
theorem inferred (b:ℕ)(g:ℕ→ℕ→ℝ)(E:Expansion b g):g 1 0=MellinOddGravityThreshold.G b*(shift b:ℝ):=
  (MellinOddGravitySpectrum.inferred b g E 1 0).trans (scalar b)
#print axioms scalar
#print axioms inferred
end
end AdS4CFT3.MellinOddGravityFirstExcited
