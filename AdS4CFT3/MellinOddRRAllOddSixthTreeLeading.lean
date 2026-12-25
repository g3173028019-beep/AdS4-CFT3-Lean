import AdS4CFT3.MellinOddRRAllOddFifthTreeNormRatios
import AdS4CFT3.MellinOddKKAllSpinFirstInward
/-!
# Actual p13 leading tree charge and p11 first inward charge

The leading charge recurrence is evaluated at the original
absolute tree normalization; the first inward charge is the
previously proved general physical published rational factor.
-/
namespace AdS4CFT3.MellinOddRRAllOddSixthTreeLeading
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFirstRadialWeightShifts (poch_shift)
open MellinOddKKAbsoluteLeadingFormula (closed)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKChargeReadout (spectrum)
open MellinOddRRAllOddFifthTreeNormRatios (L₁₁)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

def L₁₃ (J:ℚ):ℚ:=L₁₁ J*6*(2*J+11)/(11*(J+6))

theorem gravity5:gravity 5=4996992:=by
  norm_num [gravity,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,
    Nat.factorial,Nat.doubleFactorial]

theorem leading_closed (J:ℕ):closed 13 J=closed 3 J*L₁₃ J:=by
  have H:closed 13 J=closed 11 J*(6*(2*(J:ℚ)+11)/(11*((J:ℚ)+6))):=by
    unfold closed
    norm_num only [show ((13:ℚ)+1)/2=7 by norm_num,show ((11:ℚ)+1)/2=6 by norm_num]
    rw [show (13/2:ℚ)=11/2+1 by norm_num,poch_shift (by norm_num:0<(11/2:ℚ)),
      show (7:ℚ)=6+1 by norm_num,poch_shift (by norm_num:0<(6:ℚ))]
    field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring
  rw [H,MellinOddRRAllOddFifthTreeNormRatios.leading_closed]
  unfold L₁₃
  ring

theorem leading_actual (l:ℕ):spectrum 13 0 l=spectrum 3 0 l*L₁₃ (2*l:ℕ):=by
  have H:=MellinOddKKAbsoluteLeadingFormula.actual 13 l (by norm_num)
  have G:=MellinOddKKAbsoluteLeadingFormula.actual 3 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H G
  rw [H,G]
  exact leading_closed (2*l)

theorem first11 (l:ℕ):spectrum 11 1 l=spectrum 11 0 l*published (2*l:ℕ) 11:=by
  have H:=MellinOddKKAllSpinFirstInward.actual 11 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H
  exact H

#print axioms leading_actual
#print axioms first11
end
end AdS4CFT3.MellinOddRRAllOddSixthTreeLeading
