import AdS4CFT3.MellinOddRRAllOddSixthRawCore
import AdS4CFT3.MellinOddRROddSevenTreeNormalization
/-!
# Actual sixth-shell free spinning Gram norm for charge 3

The scalar factor and all six actual spin Gamma ladders belong
to the original free CFT data. Their relative finite products
are independent of the RR loop readout.
-/
namespace AdS4CFT3.MellinOddRRAllOddSixthTreeNorm0
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFiniteTwistCutFrame (free)
open MellinOddKKSpinningFreeNorm (spin factor coord)
open MellinOddRRAllOddSixthRawRatio (shift)
noncomputable section

def N (J:ℚ):ℚ:=114688*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)/(2431*(J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29))

theorem scalar:free 5 0=2097152/510255:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,
    MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]

theorem exact (J:ℕ):spin 5 0 J=spin 0 0 J*N J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N
  rw [scalar]
  norm_num
  rw [show (16:ℚ)=(10:ℚ)+((6:ℕ):ℚ) by norm_num,shift (by norm_num:0<(10:ℚ))]
  rw [show (31/2:ℚ)=(21/2:ℚ)+((5:ℕ):ℚ) by norm_num,shift (by norm_num:0<(21/2:ℚ))]
  norm_num [poch]
  field_simp (disch:=first | positivity | exact
    (MellinOddKKPrimaryAngularNormalization.positive (by norm_num) _).ne') <;> ring

#print axioms exact
end
end AdS4CFT3.MellinOddRRAllOddSixthTreeNorm0
