import AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR0
import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=0, x=7

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X7
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-1024/2611389956175)*J^20 + (-1024/74611141605)*J^19 + (-21248/522277991235)*J^18 + (2358016/522277991235)*J^17 + (189049216/2611389956175)*J^16 + (7609216/74611141605)*J^15 + (-434944864/58030887915)*J^14 + (-13268970976/174092663745)*J^13 + (-126828397468/870463318725)*J^12 + (9951822932/4316347035)*J^11 + (9293407769881/522277991235)*J^10 + (19210930241183/522277991235)*J^9 + (-553899709096/4844879325)*J^8 + (-363965933254358/522277991235)*J^7 + (-396817289821867/522277991235)*J^6 + (17476708821433/8290126845)*J^5 + (163876780238126/32239382175)*J^4 + (-174141488204/19343629305)*J^3 + (-329406803048/61408347)*J^2 + (-6210720/20449)*J^1)/(1)

theorem form_exact (J:ℕ):form (7/2) J 0 7=numerator J:=by
  unfold form numerator
  norm_num [sum_range_succ,Nat.choose,Nat.descFactorial_succ,Nat.descFactorial_zero,
    MellinOddKKDirichletNodeFunctional.B,poch,Nat.factorial]
  simp only [MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq0,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq1,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq2,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq3,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq4,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq5,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq6,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq7,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq8,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq9,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq10]
  simp only [MellinOddKKFifthRadialChargeThreeCoeffBankR0.c0,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c1,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c2,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c3,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c4,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c5,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c6,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c7,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c8,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c9,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c10]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (5-0) 7=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+7) 10:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 7 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X7
