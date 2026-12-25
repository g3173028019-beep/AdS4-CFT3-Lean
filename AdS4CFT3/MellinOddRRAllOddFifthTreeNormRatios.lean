import AdS4CFT3.MellinOddRRAllOddFourthTreeNormRatios
/-!
# Actual five τ15 spinning free Gram norms

All relative factors are the true generalized-free six-Gamma
spin ladder at p=3,5,7,9,11, with the independently established
absolute leading tree coefficients. These formulas are not
fitted to the independently evaluated RR loop.
-/
namespace AdS4CFT3.MellinOddRRAllOddFifthTreeNormRatios
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFirstRadialWeightShifts (poch_shift)
open MellinOddKKAbsoluteLeadingFormula (closed two_shift)
open MellinOddKKFiniteTwistCutFrame (gravity free)
open MellinOddKKSpinningFreeNorm (spin factor coord)
open MellinOddKKChargeReadout (spectrum)
open MellinOddRRAllOddThirdTreeNormRatios (three_shift)
open MellinOddRRAllOddFourthTreeNormRatios (L₉ four_shift)
noncomputable section

theorem gravity4:gravity 4= -975744:=by
  norm_num [gravity,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free40:free 4 0=262144/76475:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free41:free 4 1=4718592/28175:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free42:free 4 2=3538944/2875:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free43:free 4 3=1572864/875:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free44:free 4 4=262144/637:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]

def L₁₁ (J:ℚ):ℚ:=L₉ J*5*(2*J+9)/(9*(J+5))
def N₀ (J:ℚ):ℚ:=28672*(J+9)*(J+10)*(J+11)*(J+12)*(J+13)/(1287*(J+5)*(2*J+19)*(2*J+21)*(2*J+23)*(2*J+25))
def N₁ (J:ℚ):ℚ:=8192*(J+9)*(J+10)*(J+11)*(J+12)*(J+13)*(2*J+9)/(1287*(J+5)*(2*J+21)*(2*J+23)*(2*J+25))
def N₂ (J:ℚ):ℚ:=2048*(J+9)*(J+10)*(J+11)*(J+12)*(J+13)*(2*J+7)*(2*J+9)/(6435*(J+5)*(2*J+23)*(2*J+25))
def N₃ (J:ℚ):ℚ:=8192*(J+9)*(J+10)*(J+11)*(J+12)*(J+13)*(2*J+5)*(2*J+7)*(2*J+9)/(2027025*(J+5)*(2*J+25))
def N₄ (J:ℚ):ℚ:=4096*(J+9)*(J+10)*(J+11)*(J+12)*(J+13)*(2*J+3)*(2*J+5)*(2*J+7)*(2*J+9)/(332026695*(J+5))

theorem five_shift {a:ℚ} (ha:0<a) (J:ℕ):
    poch (a+5) J=poch a J*(a+J)*(a+J+1)*(a+J+2)*(a+J+3)*(a+J+4)/(a*(a+1)*(a+2)*(a+3)*(a+4)):=by
  rw [show a+5=a+4+1 by ring,poch_shift (by positivity:0<a+4),four_shift ha]
  field_simp [ha.ne',show a+1≠0 by positivity,show a+2≠0 by positivity,show a+3≠0 by positivity,show a+4≠0 by positivity] <;> ring

theorem leading_closed (J:ℕ):closed 11 J=closed 3 J*L₁₁ J:=by
  have H:closed 11 J=closed 9 J*(5*(2*(J:ℚ)+9)/(9*((J:ℚ)+5))):=by
    unfold closed
    norm_num only [show ((11:ℚ)+1)/2=6 by norm_num,show ((9:ℚ)+1)/2=5 by norm_num]
    rw [show (11/2:ℚ)=9/2+1 by norm_num,poch_shift (by norm_num:0<(9/2:ℚ)),
      show (6:ℚ)=5+1 by norm_num,poch_shift (by norm_num:0<(5:ℚ))]
    field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring
  rw [H,MellinOddRRAllOddFourthTreeNormRatios.leading_closed]
  unfold L₁₁
  ring

theorem leading_actual (l:ℕ):spectrum 11 0 l=spectrum 3 0 l*L₁₁ (2*l:ℕ):=by
  have H:=MellinOddKKAbsoluteLeadingFormula.actual 11 l (by norm_num)
  have G:=MellinOddKKAbsoluteLeadingFormula.actual 3 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H G
  rw [H,G]
  exact leading_closed (2*l)

theorem spin40 (J:ℕ):spin 4 0 J=spin 0 0 J*N₀ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₀
  rw [free40]
  norm_num
  rw [show (14:ℚ)=9+5 by norm_num,five_shift (by norm_num:0<(9:ℚ)),
    show (27/2:ℚ)=19/2+4 by norm_num,four_shift (by norm_num:0<(19/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

theorem spin41 (J:ℕ):spin 4 1 J=spin 0 0 J*N₁ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₁
  rw [free41]
  norm_num
  rw [show (14:ℚ)=9+5 by norm_num,five_shift (by norm_num:0<(9:ℚ)),
    show (27/2:ℚ)=21/2+3 by norm_num,three_shift (by norm_num:0<(21/2:ℚ)),
    show (11/2:ℚ)=9/2+1 by norm_num,poch_shift (by norm_num:0<(9/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

theorem spin42 (J:ℕ):spin 4 2 J=spin 0 0 J*N₂ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₂
  rw [free42]
  norm_num
  rw [show (14:ℚ)=9+5 by norm_num,five_shift (by norm_num:0<(9:ℚ)),
    show (27/2:ℚ)=23/2+2 by norm_num,two_shift (by norm_num:0<(23/2:ℚ)),
    show (11/2:ℚ)=7/2+2 by norm_num,two_shift (by norm_num:0<(7/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

theorem spin43 (J:ℕ):spin 4 3 J=spin 0 0 J*N₃ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₃
  rw [free43]
  norm_num
  rw [show (14:ℚ)=9+5 by norm_num,five_shift (by norm_num:0<(9:ℚ)),
    show (27/2:ℚ)=25/2+1 by norm_num,poch_shift (by norm_num:0<(25/2:ℚ)),
    show (11/2:ℚ)=5/2+3 by norm_num,three_shift (by norm_num:0<(5/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

theorem spin44 (J:ℕ):spin 4 4 J=spin 0 0 J*N₄ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₄
  rw [free44]
  norm_num
  rw [show (14:ℚ)=9+5 by norm_num,five_shift (by norm_num:0<(9:ℚ)),
    show (11/2:ℚ)=3/2+4 by norm_num,four_shift (by norm_num:0<(3/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

#print axioms leading_actual
#print axioms spin40
#print axioms spin41
#print axioms spin42
#print axioms spin43
#print axioms spin44
end
end AdS4CFT3.MellinOddRRAllOddFifthTreeNormRatios
