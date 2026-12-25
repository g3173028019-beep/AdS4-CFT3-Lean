import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear0
import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear4
import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear8
import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear11
/-! Exact polynomial cancellation of the four original poles and nine ancestors. -/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorCombine
open MellinOddKKThirdRadialPrimaryFactor
open MellinOddKKThirdRadialPrimaryFactorCommon (common)
open MellinOddKKThirdRadialClosedSource (reducedThree c0 c1 c2 c3 poleThree)
open MellinOddKKSecondRadialClosedSource (poleOne poleTwo)
noncomputable section
def factorFinal (A J:ℚ):ℚ:=32*A*(2*J+9)*(2*J+11)*(2*A+2*J-1)*(2*A+2*J+1)*(2*A+2*J+3)*(2*A+2*J+7)*(2*A+2*J+9)*(2*A+2*J+11)*(4*A+2*J-1)*(4*A+2*J+1)
set_option maxHeartbeats 4000000 in
theorem clearFinal {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*reducedClosed A J=
  ((A-1)*(2*A-1)*(2*A+1)*(2*A+3)*poly A J)*factorFinal A J:=by
  unfold reducedClosed
  have P:0<96*(A+1)*(A+2)*(2*J+3)*(2*J+5)*(2*J+7)*(2*A+2*J+1)*(2*A+2*J+3)*(2*A+2*J+5)*
    (4*A+2*J+3)*(4*A+2*J+5)*(4*A+2*J+7):=by
    have A0:0<A:=by linarith
    positivity
  have E:common A J=(96*(A+1)*(A+2)*(2*J+3)*(2*J+5)*(2*J+7)*(2*A+2*J+1)*(2*A+2*J+3)*(2*A+2*J+5)*
    (4*A+2*J+3)*(4*A+2*J+5)*(4*A+2*J+7))*factorFinal A J:=by
    unfold common factorFinal;ring
  rw [E]
  field_simp [P.ne'] <;> ring
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 7000 in
theorem sum_exact {A J:ℚ} (hA:5/2<A) (hJ:0≤J):
    MellinOddKKThirdRadialPrimaryFactorTerm0.term A J+MellinOddKKThirdRadialPrimaryFactorTerm1.term A J+MellinOddKKThirdRadialPrimaryFactorTerm2.term A J+MellinOddKKThirdRadialPrimaryFactorTerm3.term A J+MellinOddKKThirdRadialPrimaryFactorTerm4.term A J+MellinOddKKThirdRadialPrimaryFactorTerm5.term A J+MellinOddKKThirdRadialPrimaryFactorTerm6.term A J+MellinOddKKThirdRadialPrimaryFactorTerm7.term A J+MellinOddKKThirdRadialPrimaryFactorTerm8.term A J+MellinOddKKThirdRadialPrimaryFactorTerm9.term A J+MellinOddKKThirdRadialPrimaryFactorTerm10.term A J+MellinOddKKThirdRadialPrimaryFactorTerm11.term A J+MellinOddKKThirdRadialPrimaryFactorTerm12.term A J=reducedClosed A J:=by
  apply (mul_right_inj' (MellinOddKKThirdRadialPrimaryFactorCommon.positive hA hJ).ne').mp
  simp only [mul_add]
  rw [MellinOddKKThirdRadialPrimaryFactorClear0.clear0 hA hJ,MellinOddKKThirdRadialPrimaryFactorClear0.clear1 hA hJ,MellinOddKKThirdRadialPrimaryFactorClear0.clear2 hA hJ,MellinOddKKThirdRadialPrimaryFactorClear0.clear3 hA hJ,MellinOddKKThirdRadialPrimaryFactorClear4.clear4 hA hJ,MellinOddKKThirdRadialPrimaryFactorClear4.clear5 hA hJ,MellinOddKKThirdRadialPrimaryFactorClear4.clear6 hA hJ,MellinOddKKThirdRadialPrimaryFactorClear4.clear7 hA hJ,MellinOddKKThirdRadialPrimaryFactorClear8.clear8 hA hJ,MellinOddKKThirdRadialPrimaryFactorClear8.clear9 hA hJ,MellinOddKKThirdRadialPrimaryFactorClear8.clear10 hA hJ,MellinOddKKThirdRadialPrimaryFactorClear11.clear11 hA hJ,MellinOddKKThirdRadialPrimaryFactorClear11.clear12 hA hJ,clearFinal hA hJ]
  unfold MellinOddKKThirdRadialPrimaryFactorTerm0.num MellinOddKKThirdRadialPrimaryFactorClear0.factor0 MellinOddKKThirdRadialPrimaryFactorTerm1.num MellinOddKKThirdRadialPrimaryFactorClear0.factor1 MellinOddKKThirdRadialPrimaryFactorTerm2.num MellinOddKKThirdRadialPrimaryFactorClear0.factor2 MellinOddKKThirdRadialPrimaryFactorTerm3.num MellinOddKKThirdRadialPrimaryFactorClear0.factor3 MellinOddKKThirdRadialPrimaryFactorTerm4.num MellinOddKKThirdRadialPrimaryFactorClear4.factor4 MellinOddKKThirdRadialPrimaryFactorTerm5.num MellinOddKKThirdRadialPrimaryFactorClear4.factor5 MellinOddKKThirdRadialPrimaryFactorTerm6.num MellinOddKKThirdRadialPrimaryFactorClear4.factor6 MellinOddKKThirdRadialPrimaryFactorTerm7.num MellinOddKKThirdRadialPrimaryFactorClear4.factor7 MellinOddKKThirdRadialPrimaryFactorTerm8.num MellinOddKKThirdRadialPrimaryFactorClear8.factor8 MellinOddKKThirdRadialPrimaryFactorTerm9.num MellinOddKKThirdRadialPrimaryFactorClear8.factor9 MellinOddKKThirdRadialPrimaryFactorTerm10.num MellinOddKKThirdRadialPrimaryFactorClear8.factor10 MellinOddKKThirdRadialPrimaryFactorTerm11.num MellinOddKKThirdRadialPrimaryFactorClear11.factor11 MellinOddKKThirdRadialPrimaryFactorTerm12.num MellinOddKKThirdRadialPrimaryFactorClear11.factor12 poly factorFinal
  ring

theorem reduced {A J:ℚ} (hA:5/2<A) (hJ:0≤J):residue A J=closed A J:=by
  have A0:0<A:=by linarith
  have F:factor A J≠0:=by unfold factor;positivity
  have H:residue A J/factor A J=MellinOddKKThirdRadialPrimaryFactorTerm0.term A J + MellinOddKKThirdRadialPrimaryFactorTerm1.term A J + MellinOddKKThirdRadialPrimaryFactorTerm2.term A J + MellinOddKKThirdRadialPrimaryFactorTerm3.term A J + MellinOddKKThirdRadialPrimaryFactorTerm4.term A J + MellinOddKKThirdRadialPrimaryFactorTerm5.term A J + MellinOddKKThirdRadialPrimaryFactorTerm6.term A J + MellinOddKKThirdRadialPrimaryFactorTerm7.term A J + MellinOddKKThirdRadialPrimaryFactorTerm8.term A J + MellinOddKKThirdRadialPrimaryFactorTerm9.term A J + MellinOddKKThirdRadialPrimaryFactorTerm10.term A J + MellinOddKKThirdRadialPrimaryFactorTerm11.term A J + MellinOddKKThirdRadialPrimaryFactorTerm12.term A J:=by
    unfold residue source subLeading subFirst subSecond reducedThree MellinOddKKThirdRadialPrimaryFactorTerm0.term MellinOddKKThirdRadialPrimaryFactorTerm1.term MellinOddKKThirdRadialPrimaryFactorTerm2.term MellinOddKKThirdRadialPrimaryFactorTerm3.term MellinOddKKThirdRadialPrimaryFactorTerm4.term MellinOddKKThirdRadialPrimaryFactorTerm5.term MellinOddKKThirdRadialPrimaryFactorTerm6.term MellinOddKKThirdRadialPrimaryFactorTerm7.term MellinOddKKThirdRadialPrimaryFactorTerm8.term MellinOddKKThirdRadialPrimaryFactorTerm9.term MellinOddKKThirdRadialPrimaryFactorTerm10.term MellinOddKKThirdRadialPrimaryFactorTerm11.term MellinOddKKThirdRadialPrimaryFactorTerm12.term
    ring
  rw [sum_exact hA hJ] at H
  unfold closed
  have E:residue A J=reducedClosed A J*factor A J:=(div_eq_iff F).mp H
  rw [E,mul_comm]
#print axioms reduced
end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorCombine
