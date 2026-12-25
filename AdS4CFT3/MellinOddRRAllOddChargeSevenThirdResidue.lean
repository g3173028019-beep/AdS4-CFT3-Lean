import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear0
import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear4
import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear8
import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear11
/-!
# Physical charge p=7 third-radial tree residue, all even spins

The thirteen original exact cleared contributions are already checked.
Only the charge-seven specialization of their final polynomial sum is
needed for the Mellin s17 / physical τ13 RR optical comparison. The old generic two-variable
combination is not rebuilt, nor is a historical numerical table used.
-/
namespace AdS4CFT3.MellinOddRRAllOddChargeSevenThirdResidue
open MellinOddKKThirdRadialPrimaryFactor
open MellinOddKKThirdRadialPrimaryFactorCommon (common)
open MellinOddKKThirdRadialClosedSource (reducedThree c0 c1 c2 c3 poleThree)
open MellinOddKKSecondRadialClosedSource (poleOne poleTwo)
noncomputable section
def factorFinal (J:ℚ):ℚ:=32*(11/2)*(2*J+9)*(2*J+11)*(2*(11/2)+2*J-1)*(2*(11/2)+2*J+1)*(2*(11/2)+2*J+3)*(2*(11/2)+2*J+7)*(2*(11/2)+2*J+9)*(2*(11/2)+2*J+11)*(4*(11/2)+2*J-1)*(4*(11/2)+2*J+1)
set_option maxHeartbeats 4000000 in
theorem clearFinal {J:ℚ} (hJ:0≤J):common (11/2) J*reducedClosed (11/2) J=
  (((11/2)-1)*(2*(11/2)-1)*(2*(11/2)+1)*(2*(11/2)+3)*poly (11/2) J)*factorFinal J:=by
  unfold reducedClosed
  have P:0<96*((11/2)+1)*((11/2)+2)*(2*J+3)*(2*J+5)*(2*J+7)*(2*(11/2)+2*J+1)*(2*(11/2)+2*J+3)*(2*(11/2)+2*J+5)*
    (4*(11/2)+2*J+3)*(4*(11/2)+2*J+5)*(4*(11/2)+2*J+7):=by
    positivity
  have E:common (11/2) J=(96*((11/2)+1)*((11/2)+2)*(2*J+3)*(2*J+5)*(2*J+7)*(2*(11/2)+2*J+1)*(2*(11/2)+2*J+3)*(2*(11/2)+2*J+5)*
    (4*(11/2)+2*J+3)*(4*(11/2)+2*J+5)*(4*(11/2)+2*J+7))*factorFinal J:=by
    unfold common factorFinal;norm_num;ring
  rw [E]
  field_simp [P.ne'] <;> ring
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 7000 in
theorem sum_exact {J:ℚ} (hJ:0≤J):
    MellinOddKKThirdRadialPrimaryFactorTerm0.term (11/2) J+MellinOddKKThirdRadialPrimaryFactorTerm1.term (11/2) J+MellinOddKKThirdRadialPrimaryFactorTerm2.term (11/2) J+MellinOddKKThirdRadialPrimaryFactorTerm3.term (11/2) J+MellinOddKKThirdRadialPrimaryFactorTerm4.term (11/2) J+MellinOddKKThirdRadialPrimaryFactorTerm5.term (11/2) J+MellinOddKKThirdRadialPrimaryFactorTerm6.term (11/2) J+MellinOddKKThirdRadialPrimaryFactorTerm7.term (11/2) J+MellinOddKKThirdRadialPrimaryFactorTerm8.term (11/2) J+MellinOddKKThirdRadialPrimaryFactorTerm9.term (11/2) J+MellinOddKKThirdRadialPrimaryFactorTerm10.term (11/2) J+MellinOddKKThirdRadialPrimaryFactorTerm11.term (11/2) J+MellinOddKKThirdRadialPrimaryFactorTerm12.term (11/2) J=reducedClosed (11/2) J:=by
  apply (mul_right_inj' (MellinOddKKThirdRadialPrimaryFactorCommon.positive (by norm_num:5/2<(11/2:ℚ)) hJ).ne').mp
  simp only [mul_add]
  rw [MellinOddKKThirdRadialPrimaryFactorClear0.clear0 (by norm_num:5/2<(11/2:ℚ)) hJ,MellinOddKKThirdRadialPrimaryFactorClear0.clear1 (by norm_num:5/2<(11/2:ℚ)) hJ,MellinOddKKThirdRadialPrimaryFactorClear0.clear2 (by norm_num:5/2<(11/2:ℚ)) hJ,MellinOddKKThirdRadialPrimaryFactorClear0.clear3 (by norm_num:5/2<(11/2:ℚ)) hJ,MellinOddKKThirdRadialPrimaryFactorClear4.clear4 (by norm_num:5/2<(11/2:ℚ)) hJ,MellinOddKKThirdRadialPrimaryFactorClear4.clear5 (by norm_num:5/2<(11/2:ℚ)) hJ,MellinOddKKThirdRadialPrimaryFactorClear4.clear6 (by norm_num:5/2<(11/2:ℚ)) hJ,MellinOddKKThirdRadialPrimaryFactorClear4.clear7 (by norm_num:5/2<(11/2:ℚ)) hJ,MellinOddKKThirdRadialPrimaryFactorClear8.clear8 (by norm_num:5/2<(11/2:ℚ)) hJ,MellinOddKKThirdRadialPrimaryFactorClear8.clear9 (by norm_num:5/2<(11/2:ℚ)) hJ,MellinOddKKThirdRadialPrimaryFactorClear8.clear10 (by norm_num:5/2<(11/2:ℚ)) hJ,MellinOddKKThirdRadialPrimaryFactorClear11.clear11 (by norm_num:5/2<(11/2:ℚ)) hJ,MellinOddKKThirdRadialPrimaryFactorClear11.clear12 (by norm_num:5/2<(11/2:ℚ)) hJ,clearFinal hJ]
  unfold MellinOddKKThirdRadialPrimaryFactorTerm0.num MellinOddKKThirdRadialPrimaryFactorClear0.factor0 MellinOddKKThirdRadialPrimaryFactorTerm1.num MellinOddKKThirdRadialPrimaryFactorClear0.factor1 MellinOddKKThirdRadialPrimaryFactorTerm2.num MellinOddKKThirdRadialPrimaryFactorClear0.factor2 MellinOddKKThirdRadialPrimaryFactorTerm3.num MellinOddKKThirdRadialPrimaryFactorClear0.factor3 MellinOddKKThirdRadialPrimaryFactorTerm4.num MellinOddKKThirdRadialPrimaryFactorClear4.factor4 MellinOddKKThirdRadialPrimaryFactorTerm5.num MellinOddKKThirdRadialPrimaryFactorClear4.factor5 MellinOddKKThirdRadialPrimaryFactorTerm6.num MellinOddKKThirdRadialPrimaryFactorClear4.factor6 MellinOddKKThirdRadialPrimaryFactorTerm7.num MellinOddKKThirdRadialPrimaryFactorClear4.factor7 MellinOddKKThirdRadialPrimaryFactorTerm8.num MellinOddKKThirdRadialPrimaryFactorClear8.factor8 MellinOddKKThirdRadialPrimaryFactorTerm9.num MellinOddKKThirdRadialPrimaryFactorClear8.factor9 MellinOddKKThirdRadialPrimaryFactorTerm10.num MellinOddKKThirdRadialPrimaryFactorClear8.factor10 MellinOddKKThirdRadialPrimaryFactorTerm11.num MellinOddKKThirdRadialPrimaryFactorClear11.factor11 MellinOddKKThirdRadialPrimaryFactorTerm12.num MellinOddKKThirdRadialPrimaryFactorClear11.factor12 poly factorFinal
  norm_num
  ring

theorem reduced {J:ℚ} (hJ:0≤J):residue (11/2) J=closed (11/2) J:=by
  have F:factor (11/2) J≠0:=by unfold factor;positivity
  have H:residue (11/2) J/factor (11/2) J=MellinOddKKThirdRadialPrimaryFactorTerm0.term (11/2) J + MellinOddKKThirdRadialPrimaryFactorTerm1.term (11/2) J + MellinOddKKThirdRadialPrimaryFactorTerm2.term (11/2) J + MellinOddKKThirdRadialPrimaryFactorTerm3.term (11/2) J + MellinOddKKThirdRadialPrimaryFactorTerm4.term (11/2) J + MellinOddKKThirdRadialPrimaryFactorTerm5.term (11/2) J + MellinOddKKThirdRadialPrimaryFactorTerm6.term (11/2) J + MellinOddKKThirdRadialPrimaryFactorTerm7.term (11/2) J + MellinOddKKThirdRadialPrimaryFactorTerm8.term (11/2) J + MellinOddKKThirdRadialPrimaryFactorTerm9.term (11/2) J + MellinOddKKThirdRadialPrimaryFactorTerm10.term (11/2) J + MellinOddKKThirdRadialPrimaryFactorTerm11.term (11/2) J + MellinOddKKThirdRadialPrimaryFactorTerm12.term (11/2) J:=by
    unfold residue source subLeading subFirst subSecond reducedThree MellinOddKKThirdRadialPrimaryFactorTerm0.term MellinOddKKThirdRadialPrimaryFactorTerm1.term MellinOddKKThirdRadialPrimaryFactorTerm2.term MellinOddKKThirdRadialPrimaryFactorTerm3.term MellinOddKKThirdRadialPrimaryFactorTerm4.term MellinOddKKThirdRadialPrimaryFactorTerm5.term MellinOddKKThirdRadialPrimaryFactorTerm6.term MellinOddKKThirdRadialPrimaryFactorTerm7.term MellinOddKKThirdRadialPrimaryFactorTerm8.term MellinOddKKThirdRadialPrimaryFactorTerm9.term MellinOddKKThirdRadialPrimaryFactorTerm10.term MellinOddKKThirdRadialPrimaryFactorTerm11.term MellinOddKKThirdRadialPrimaryFactorTerm12.term
    ring
  rw [sum_exact hJ] at H
  unfold closed
  have E:residue (11/2) J=reducedClosed (11/2) J*factor (11/2) J:=(div_eq_iff F).mp H
  rw [E,mul_comm]
#print axioms reduced
end
end AdS4CFT3.MellinOddRRAllOddChargeSevenThirdResidue
