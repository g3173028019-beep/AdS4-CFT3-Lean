import AdS4CFT3.MellinOddRRAllOddSixthTreeLeading
import AdS4CFT3.MellinOddRRAllOddUniversalTreeLeading
/-!
# True p15 leading / p13 first inward tree coefficient

One exact Pochhammer step at the new physical charge from the
already proved absolute leading theorem and the universal first
inward physical theorem. No historical tree rows rebuilt.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhTreeLeading
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFirstRadialWeightShifts (poch_shift)
open MellinOddKKAbsoluteLeadingFormula (closed)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKChargeReadout (spectrum)
open MellinOddRRAllOddSixthTreeLeading (L₁₃)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

def L₁₅ (J:ℚ):ℚ:=L₁₃ J*7*(2*J+13)/(13*(J+7))

theorem gravity6:gravity 6=-24710400:=by
  norm_num [gravity,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,
    Nat.factorial,Nat.doubleFactorial]

theorem leading_closed (J:ℕ):closed 15 J=closed 3 J*L₁₅ J:=by
  have H:closed 15 J=closed 13 J*(7*(2*(J:ℚ)+13)/(13*((J:ℚ)+7))):=by
    unfold closed
    norm_num only [show ((15:ℚ)+1)/2=8 by norm_num,show ((13:ℚ)+1)/2=7 by norm_num]
    rw [show (15/2:ℚ)=13/2+1 by norm_num,poch_shift (by norm_num:0<(13/2:ℚ)),
      show (8:ℚ)=7+1 by norm_num,poch_shift (by norm_num:0<(7:ℚ))]
    field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring
  rw [H,MellinOddRRAllOddSixthTreeLeading.leading_closed]
  unfold L₁₅
  ring

theorem leading_actual (l:ℕ):spectrum 15 0 l=spectrum 3 0 l*L₁₅ (2*l:ℕ):=by
  have H:=MellinOddKKAbsoluteLeadingFormula.actual 15 l (by norm_num)
  have G:=MellinOddKKAbsoluteLeadingFormula.actual 3 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H G
  rw [H,G]
  exact leading_closed (2*l)

theorem first13 (l:ℕ):spectrum 13 1 l=spectrum 13 0 l*published (2*l:ℕ) 13:=by
  have H:=MellinOddKKAllSpinFirstInward.actual 13 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H
  exact H

#print axioms leading_actual
#print axioms first13
end
end AdS4CFT3.MellinOddRRAllOddSeventhTreeLeading
