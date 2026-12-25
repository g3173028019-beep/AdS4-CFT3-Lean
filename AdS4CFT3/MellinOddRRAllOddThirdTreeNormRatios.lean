import AdS4CFT3.MellinOddRRAllOddTreeNormRatios
/-!
# Actual spinning free norms of the three τ11 charge channels

All relative Gamma shifts in the p=3,5,7 free norms
are taken from the original generalized-free formula.
The three resulting rational functions are not fitted
to the independently computed RR loop.
-/
namespace AdS4CFT3.MellinOddRRAllOddThirdTreeNormRatios
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFirstRadialWeightShifts (poch_shift)
open MellinOddKKAbsoluteLeadingFormula (closed two_shift)
open MellinOddKKFiniteTwistCutFrame (gravity free)
open MellinOddKKSpinningFreeNorm (spin factor coord)
open MellinOddKKChargeReadout (spectrum)
open MellinOddRRAllOddTreeNormRatios (L)
noncomputable section

theorem gravity2:gravity 2= -31360:=by
  norm_num [gravity,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free20:free 2 0=2048/935:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free21:free 2 1=10240/561:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free22:free 2 2=2048/165:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]

def L₇ (J:ℚ):ℚ:=L J*3*(2*J+5)/(5*(J+3))
def N₀ (J:ℚ):ℚ:=160*(J+7)*(J+8)*(J+9)/(33*(J+5)*(2*J+15)*(2*J+17))
def N₁ (J:ℚ):ℚ:=160*(J+7)*(J+8)*(J+9)*(2*J+5)/(297*(J+5)*(2*J+17))
def N₂ (J:ℚ):ℚ:=32*(J+7)*(J+8)*(J+9)*(2*J+3)*(2*J+5)/(4455*(J+5))

theorem three_shift {a:ℚ} (ha:0<a) (J:ℕ):
    poch (a+3) J=poch a J*(a+J)*(a+J+1)*(a+J+2)/(a*(a+1)*(a+2)):=by
  rw [show a+3=a+2+1 by ring,poch_shift (by positivity:0<a+2),two_shift ha]
  field_simp [ha.ne',show a+1≠0 by positivity,show a+2≠0 by positivity] <;> ring

theorem leading_closed (J:ℕ):closed 7 J=closed 3 J*L₇ J:=by
  have H:closed 7 J=closed 5 J*(3*(2*(J:ℚ)+5)/(5*((J:ℚ)+3))):=by
    unfold closed
    norm_num only [show ((7:ℚ)+1)/2=4 by norm_num,show ((5:ℚ)+1)/2=3 by norm_num]
    rw [show (7/2:ℚ)=5/2+1 by norm_num,poch_shift (by norm_num:0<(5/2:ℚ)),
      show (4:ℚ)=3+1 by norm_num,poch_shift (by norm_num:0<(3:ℚ))]
    field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring
  rw [H,MellinOddRRAllOddTreeNormRatios.leading_closed]
  unfold L₇
  ring

theorem leading_actual (l:ℕ):spectrum 7 0 l=spectrum 3 0 l*L₇ (2*l:ℕ):=by
  have H:=MellinOddKKAbsoluteLeadingFormula.actual 7 l (by norm_num)
  have G:=MellinOddKKAbsoluteLeadingFormula.actual 3 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H G
  rw [H,G]
  exact leading_closed (2*l)

theorem spin20 (J:ℕ):spin 2 0 J=spin 0 0 J*N₀ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₀
  rw [free20]
  norm_num
  rw [show (10:ℚ)=7+3 by norm_num,three_shift (by norm_num:0<(7:ℚ)),
    show (19/2:ℚ)=15/2+2 by norm_num,two_shift (by norm_num:0<(15/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

theorem spin21 (J:ℕ):spin 2 1 J=spin 0 0 J*N₁ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₁
  rw [free21]
  norm_num
  rw [show (10:ℚ)=7+3 by norm_num,three_shift (by norm_num:0<(7:ℚ)),
    show (19/2:ℚ)=17/2+1 by norm_num,poch_shift (by norm_num:0<(17/2:ℚ)),
    show (7/2:ℚ)=5/2+1 by norm_num,poch_shift (by norm_num:0<(5/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

theorem spin22 (J:ℕ):spin 2 2 J=spin 0 0 J*N₂ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₂
  rw [free22]
  norm_num
  rw [show (10:ℚ)=7+3 by norm_num,three_shift (by norm_num:0<(7:ℚ)),
    show (7/2:ℚ)=3/2+2 by norm_num,two_shift (by norm_num:0<(3/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

#print axioms leading_actual
#print axioms spin20
#print axioms spin21
#print axioms spin22
end
end AdS4CFT3.MellinOddRRAllOddThirdTreeNormRatios
