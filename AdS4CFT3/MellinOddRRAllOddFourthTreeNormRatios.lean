import AdS4CFT3.MellinOddRRAllOddThirdTreeNormRatios
/-!
# Actual τ13 free spinning norms and protected leading charge ratio

The four independent charge channels are p=3,5,7,9. All
spin-dependent factors come from their actual six-Gamma free
norm, and the p9/p3 leading ratio from the physical tree source.
-/
namespace AdS4CFT3.MellinOddRRAllOddFourthTreeNormRatios
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFirstRadialWeightShifts (poch_shift)
open MellinOddKKAbsoluteLeadingFormula (closed two_shift)
open MellinOddKKFiniteTwistCutFrame (gravity free)
open MellinOddKKSpinningFreeNorm (spin factor coord)
open MellinOddKKChargeReadout (spectrum)
open MellinOddRRAllOddThirdTreeNormRatios (L₇ three_shift)
noncomputable section

theorem gravity3:gravity 3=181440:=by
  norm_num [gravity,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free30:free 3 0=81920/29393:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free31:free 3 1=327680/5187:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free32:free 3 2=16384/91:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free33:free 3 3=65536/1001:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]

def L₉ (J:ℚ):ℚ:=L₇ J*4*(2*J+7)/(7*(J+4))
def N₀ (J:ℚ):ℚ:=4480*(J+8)*(J+9)*(J+10)*(J+11)/(429*(J+5)*(2*J+17)*(2*J+19)*(2*J+21))
def N₁ (J:ℚ):ℚ:=2560*(J+8)*(J+9)*(J+10)*(J+11)*(2*J+7)/(1287*(J+5)*(2*J+19)*(2*J+21))
def N₂ (J:ℚ):ℚ:=128*(J+8)*(J+9)*(J+10)*(J+11)*(2*J+5)*(2*J+7)/(2145*(J+5)*(2*J+21))
def N₃ (J:ℚ):ℚ:=512*(J+8)*(J+9)*(J+10)*(J+11)*(2*J+3)*(2*J+5)*(2*J+7)/(1486485*(J+5))

theorem four_shift {a:ℚ} (ha:0<a) (J:ℕ):
    poch (a+4) J=poch a J*(a+J)*(a+J+1)*(a+J+2)*(a+J+3)/(a*(a+1)*(a+2)*(a+3)):=by
  rw [show a+4=a+3+1 by ring,poch_shift (by positivity:0<a+3),three_shift ha]
  field_simp [ha.ne',show a+1≠0 by positivity,show a+2≠0 by positivity,show a+3≠0 by positivity] <;> ring

theorem leading_closed (J:ℕ):closed 9 J=closed 3 J*L₉ J:=by
  have H:closed 9 J=closed 7 J*(4*(2*(J:ℚ)+7)/(7*((J:ℚ)+4))):=by
    unfold closed
    norm_num only [show ((9:ℚ)+1)/2=5 by norm_num,show ((7:ℚ)+1)/2=4 by norm_num]
    rw [show (9/2:ℚ)=7/2+1 by norm_num,poch_shift (by norm_num:0<(7/2:ℚ)),
      show (5:ℚ)=4+1 by norm_num,poch_shift (by norm_num:0<(4:ℚ))]
    field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring
  rw [H,MellinOddRRAllOddThirdTreeNormRatios.leading_closed]
  unfold L₉
  ring

theorem leading_actual (l:ℕ):spectrum 9 0 l=spectrum 3 0 l*L₉ (2*l:ℕ):=by
  have H:=MellinOddKKAbsoluteLeadingFormula.actual 9 l (by norm_num)
  have G:=MellinOddKKAbsoluteLeadingFormula.actual 3 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H G
  rw [H,G]
  exact leading_closed (2*l)

theorem spin30 (J:ℕ):spin 3 0 J=spin 0 0 J*N₀ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₀
  rw [free30]
  norm_num
  rw [show (12:ℚ)=8+4 by norm_num,four_shift (by norm_num:0<(8:ℚ)),
    show (23/2:ℚ)=17/2+3 by norm_num,three_shift (by norm_num:0<(17/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

theorem spin31 (J:ℕ):spin 3 1 J=spin 0 0 J*N₁ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₁
  rw [free31]
  norm_num
  rw [show (12:ℚ)=8+4 by norm_num,four_shift (by norm_num:0<(8:ℚ)),
    show (23/2:ℚ)=19/2+2 by norm_num,two_shift (by norm_num:0<(19/2:ℚ)),
    show (9/2:ℚ)=7/2+1 by norm_num,poch_shift (by norm_num:0<(7/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

theorem spin32 (J:ℕ):spin 3 2 J=spin 0 0 J*N₂ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₂
  rw [free32]
  norm_num
  rw [show (12:ℚ)=8+4 by norm_num,four_shift (by norm_num:0<(8:ℚ)),
    show (23/2:ℚ)=21/2+1 by norm_num,poch_shift (by norm_num:0<(21/2:ℚ)),
    show (9/2:ℚ)=5/2+2 by norm_num,two_shift (by norm_num:0<(5/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

theorem spin33 (J:ℕ):spin 3 3 J=spin 0 0 J*N₃ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₃
  rw [free33]
  norm_num
  rw [show (12:ℚ)=8+4 by norm_num,four_shift (by norm_num:0<(8:ℚ)),
    show (9/2:ℚ)=3/2+3 by norm_num,three_shift (by norm_num:0<(3/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

#print axioms leading_actual
#print axioms spin30
#print axioms spin31
#print axioms spin32
#print axioms spin33
end
end AdS4CFT3.MellinOddRRAllOddFourthTreeNormRatios
