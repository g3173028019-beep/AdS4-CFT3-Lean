import AdS4CFT3.MellinOddRRAllOddSixthRawCore
import AdS4CFT3.MellinOddRROddSevenTreeNormalization
/-!
# Actual sixth-shell free spinning Gram norm for charge 7

The scalar factor and all six actual spin Gamma ladders belong
to the original free CFT data. Their relative finite products
are independent of the RR loop readout.
-/
namespace AdS4CFT3.MellinOddRRAllOddSixthTreeNorm2
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFiniteTwistCutFrame (free)
open MellinOddKKSpinningFreeNorm (spin factor coord)
open MellinOddRRAllOddSixthRawRatio (shift)
noncomputable section

def N (J:ℚ):ℚ:=8192*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11)/(5967*(J + 5)*(2*J + 25)*(2*J + 27)*(2*J + 29))

theorem scalar:free 5 2=126877696/22185:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,
    MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]

theorem exact (J:ℕ):spin 5 2 J=spin 0 0 J*N J:=by
  rw [MellinOddRROddSevenTreeNormalization.norm_spin]
  unfold spin factor coord N
  rw [scalar]
  norm_num
  rw [show (16:ℚ)=(10:ℚ)+((6:ℕ):ℚ) by norm_num,shift (by norm_num:0<(10:ℚ))]
  rw [show (31/2:ℚ)=(25/2:ℚ)+((3:ℕ):ℚ) by norm_num,shift (by norm_num:0<(25/2:ℚ))]
  rw [show (13/2:ℚ)=(9/2:ℚ)+((2:ℕ):ℚ) by norm_num,shift (by norm_num:0<(9/2:ℚ))]
  norm_num [poch]
  field_simp (disch:=first | positivity | exact
    (MellinOddKKPrimaryAngularNormalization.positive (by norm_num) _).ne') <;> ring

#print axioms exact
end
end AdS4CFT3.MellinOddRRAllOddSixthTreeNorm2
