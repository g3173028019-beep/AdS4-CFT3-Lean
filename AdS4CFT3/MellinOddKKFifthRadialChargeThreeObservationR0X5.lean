import AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR0
import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=0, x=5

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X5
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-1024/2611389956175)*J^20 + (-1024/104455598247)*J^19 + (69376/1566833973705)*J^18 + (35584/10956880935)*J^17 + (1207780736/54839189079675)*J^16 + (-182752384/843679831995)*J^15 + (-445583968/142439452155)*J^14 + (-36992940832/10967837815935)*J^13 + (901269633988/7834169868525)*J^12 + (5146683469996/10967837815935)*J^11 + (-15765140464219/10967837815935)*J^10 + (-120309984315713/10967837815935)*J^9 + (862455998986/602628451425)*J^8 + (90449916565378/843679831995)*J^7 + (41595680997433/522277991235)*J^6 + (-610486313889521/1218648646215)*J^5 + (-859380732250412/2031081077025)*J^4 + (22136438145356/19343629305)*J^3 + (91436766208/184225041)*J^2 + (-237417920/265837)*J^1)/(1)

theorem form_exact (J:ℕ):form (7/2) J 0 5=numerator J:=by
  unfold form numerator
  norm_num [sum_range_succ,Nat.choose,Nat.descFactorial_succ,Nat.descFactorial_zero,
    MellinOddKKDirichletNodeFunctional.B,poch,Nat.factorial]
  simp only [MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq0,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq1,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq2,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq3,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq4,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq5,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq6,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq7,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq8,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq9,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq10]
  simp only [MellinOddKKFifthRadialChargeThreeCoeffBankR0.c0,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c1,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c2,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c3,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c4,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c5,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c6,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c7,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c8,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c9,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c10]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (5-0) 5=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+5) 10:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 5 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X5
