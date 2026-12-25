import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=0, x=1

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-1024/2611389956175)*J^20 + (-1024/522277991235)*J^19 + (7424/58030887915)*J^18 + (1280/2678348673)*J^17 + (-1666432/96718146525)*J^16 + (-2436736/58030887915)*J^15 + (640039072/522277991235)*J^14 + (11856736/8035046019)*J^13 + (-66528524/1366504425)*J^12 + (-90431596/13391743365)*J^11 + (4682447149/4463914455)*J^10 + (-68704837/99198099)*J^9 + (-28948398864934/2611389956175)*J^8 + (6311760623906/522277991235)*J^7 + (8864481718843/174092663745)*J^6 + (-55802158901/892782891)*J^5 + (-7670812863232/96718146525)*J^4 + (84815210108/921125205)*J^3 + (147507440/8772621)*J^2 + (-4341120/224939)*J^1)/(1)

theorem form_exact (J:ℕ):form (7/2) J 0 1=numerator J:=by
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
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (5-0) 1=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+1) 10:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 1 H (by decide)
  -- Normalize the same literal natural casts on both sides before rewriting.
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X1
