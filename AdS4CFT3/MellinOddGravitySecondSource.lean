import AdS4CFT3.MellinOddGravityFirstExcited
/-! # Closed normalized radial/angular source for the second scalar excitation
Finite pole weights have no large factorials after normalization. The
identities below follow from the positive resolution of the actual two
crossed Barnes contours, not from sampled values of the charge. -/
namespace AdS4CFT3.MellinOddGravitySecondSource
open Finset
open MellinOddGravityJetQ (R Q aQ)
open MellinOddGravityThresholdU (BQ fac rp)
open MellinOddGravityPositiveJets (weight amp side A X')
open MellinOddGravityJetPoles (c keep lift)
open MellinEvenKKR4Sum (f fp)
open MellinOddGravityFirstExcited (p)
noncomputable section
def wt (b r k:ℕ):ℚ:=BQ b*R r (aQ b)*c b r k*R k (BQ b)/(f r*R (2*r) (2*BQ b))
theorem finite (b r k:ℕ):weight b r k=wt b r k:=by
  unfold weight amp wt
  rw [show b+k+2=(b+2)+k by omega,fac (b+2) k,show 2*b+2*r+5=(2*b+5)+2*r by omega,fac (2*b+5) (2*r),
    MellinKKPhaseGrowth.fs (2*b+5),show ((b+2:ℕ):ℚ)+1=BQ b by unfold BQ;push_cast;ring,
    show ((2*b+5:ℕ):ℚ)+1=2*BQ b by unfold BQ;push_cast;ring]
  have q:0<2*BQ b:=by unfold BQ;positivity
  field_simp [(fp _).ne',(rp q _).ne'] <;>ring
def U (b r n:ℕ):ℚ:=∑k∈range (r+1),wt b r k*MellinOddGravityDisplacedPole.source (A b r) (X' b r k) n
theorem emit (b r n:ℕ):Q b r n=(MellinOddGravityJetCrossing.act (A b r) (U b r) n+U b r n)/2:=by
  have h:side false b r=U b r:=by funext i;rw [MellinOddGravityPositiveJets.unreflected];simp only [U,finite]
  rw [MellinOddGravityPositiveJets.both,MellinOddGravityPositiveJets.crossing,h]
def q₀₄ (p:ℚ):ℚ:=(p+4)*(p+6)*(p+8)*(p+10)*(p^4+38*p^3+551*p^2+3634*p+9264)/(6144*(p+5)*(p+7)*(p+9)*(p+11))
def q₁₂ (p:ℚ):ℚ:=(p+6)*(p+8)*(p^5+34*p^4+439*p^3+2658*p^2+7452*p+7896)/(256*(p+5)*(p+7)*(p+9)*(p+11))
def q₂₀ (p:ℚ):ℚ:=(p^6+36*p^5+515*p^4+3756*p^3+14812*p^2+30176*p+25152)/(128*(p+5)*(p+7)*(p+9)*(p+11))
macro "small_row" : tactic =>`(tactic|
  (rw [emit];norm_num [MellinOddGravityJetCrossing.act,MellinOddGravityJetCrossing.w,U,wt,Finset.sum_range_succ,
     MellinOddGravityDisplacedPole.source,A,X',c,keep,lift,R,q₀₄,q₁₂,q₂₀,p,aQ,BQ,f,Nat.factorial]
   field_simp (disch:=first | positivity | linarith) <;>ring
   all_goals field_simp (disch:=first | positivity | linarith) <;>ring))
set_option maxHeartbeats 2000000
theorem row04 (b:ℕ):Q b 0 4=q₀₄ (p b):=by small_row
theorem row12 (b:ℕ):Q b 1 2=q₁₂ (p b):=by small_row
theorem row20 (b:ℕ):Q b 2 0=q₂₀ (p b):=by small_row
#print axioms row20
end
end AdS4CFT3.MellinOddGravitySecondSource
