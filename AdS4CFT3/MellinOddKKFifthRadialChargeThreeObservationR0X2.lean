import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=0, x=2

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-1024/2611389956175)*J^20 + (-2048/522277991235)*J^19 + (26368/223833424815)*J^18 + (1818368/1566833973705)*J^17 + (-15415936/1119167124075)*J^16 + (-202640896/1566833973705)*J^15 + (1344033952/1566833973705)*J^14 + (11342728736/1566833973705)*J^13 + (-35496042116/1119167124075)*J^12 + (-348331075208/1566833973705)*J^11 + (1110365159093/1566833973705)*J^10 + (5948432960599/1566833973705)*J^9 + (-71501238288932/7834169868525)*J^8 + (-997545190574/28487890431)*J^7 + (4620333948949/74611141605)*J^6 + (27772546920383/174092663745)*J^5 + (-54381206141866/290154439575)*J^4 + (-809272001596/2763375615)*J^3 + (4500276920/26317863)*J^2 + (1120370720/8772621)*J^1)/(1)

theorem form_exact (J:ℕ):form (7/2) J 0 2=numerator J:=by
  unfold form numerator
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,
    MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,
    MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,
    MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,
    MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,
    MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,
    MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,
    MellinOddKKDirichletNodeFunctional.B,poch,sum_range_succ,prod_range_succ,Nat.choose,
    Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (5-0) 2=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+2) 10:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 2 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X2
