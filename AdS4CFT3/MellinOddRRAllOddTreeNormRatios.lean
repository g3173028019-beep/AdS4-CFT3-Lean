import AdS4CFT3.MellinOddRRAllOddTreeCut
import AdS4CFT3.MellinOddRROddSevenTreeNormalization
/-!
# Actual all-spin independent tree/norm ratios between τ7 and τ9

The two charge channels of the next odd shell differ
from the first shell by explicit finite Gamma shifts.
These are ratios of independent generalized-free data,
not inferred from the RR angular source or a loop cut.
-/
namespace AdS4CFT3.MellinOddRRAllOddTreeNormRatios
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFirstRadialWeightShifts (poch_shift)
open MellinOddKKAbsoluteLeadingFormula (closed two_shift)
open MellinOddKKFiniteTwistCutFrame (gravity free)
open MellinOddKKSpinningFreeNorm (spin factor coord)
open MellinOddKKChargeReadout (spectrum)
noncomputable section

theorem gravity0:gravity 0= -576:=by norm_num [gravity,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem gravity1:gravity 1=4800:=by norm_num [gravity,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free10:free 1 0=64/39:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]
theorem free11:free 1 1=64/21:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]

def L (J:ℚ):ℚ:=2*(2*J+3)/(3*(J+2))
def N₀ (J:ℚ):ℚ:=20*(J+6)*(J+7)/(9*(J+5)*(2*J+13))
def N₁ (J:ℚ):ℚ:=20*(J+6)*(J+7)*(2*J+3)/(189*(J+5))

theorem leading_closed (J:ℕ):closed 5 J=closed 3 J*L J:=by
  unfold closed L
  norm_num only [show (5:ℚ)/2=5/2 by rfl,show ((5:ℚ)+1)/2=3 by norm_num,
    show ((3:ℚ)+1)/2=2 by norm_num]
  rw [show (5/2:ℚ)=3/2+1 by norm_num,poch_shift (by norm_num:0<(3/2:ℚ)),
    show (3:ℚ)=2+1 by norm_num,poch_shift (by norm_num:0<(2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

theorem leading_actual (l:ℕ):spectrum 5 0 l=spectrum 3 0 l*L (2*l:ℕ):=by
  have H:=MellinOddKKAbsoluteLeadingFormula.actual 5 l (by norm_num)
  have G:=MellinOddKKAbsoluteLeadingFormula.actual 3 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H G
  rw [H,G]
  exact leading_closed (2*l)

theorem spin10 (J:ℕ):spin 1 0 J=spin 0 0 J*N₀ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₀
  rw [free10]
  norm_num
  rw [show (8:ℚ)=6+2 by norm_num,two_shift (by norm_num:0<(6:ℚ)),
    show (15/2:ℚ)=13/2+1 by norm_num,poch_shift (by norm_num:0<(13/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

theorem spin11 (J:ℕ):spin 1 1 J=spin 0 0 J*N₁ J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N₁
  rw [free11]
  norm_num
  rw [show (8:ℚ)=6+2 by norm_num,two_shift (by norm_num:0<(6:ℚ)),
    show (5/2:ℚ)=3/2+1 by norm_num,poch_shift (by norm_num:0<(3/2:ℚ))]
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

#print axioms leading_actual
#print axioms spin10
#print axioms spin11
end
end AdS4CFT3.MellinOddRRAllOddTreeNormRatios
