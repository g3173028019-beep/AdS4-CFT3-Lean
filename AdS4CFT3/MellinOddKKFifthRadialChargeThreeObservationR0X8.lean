import AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR0
import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=0, x=8

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X8
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-1024/2611389956175)*J^20 + (-8192/522277991235)*J^19 + (-29440/313366794741)*J^18 + (1586944/313366794741)*J^17 + (839040128/7834169868525)*J^16 + (720012032/1566833973705)*J^15 + (-3041863648/313366794741)*J^14 + (-47304956768/313366794741)*J^13 + (-414785811404/602628451425)*J^12 + (833503713200/313366794741)*J^11 + (14870395940737/313366794741)*J^10 + (70583002644359/313366794741)*J^9 + (11882018869282/46356034725)*J^8 + (-3104658354986042/1566833973705)*J^7 + (-1008690685041205/104455598247)*J^6 + (-564816024119345/34818532749)*J^5 + (-62663678494808/41450634225)*J^4 + (10057064023844/394767945)*J^3 + (393963225488/26317863)*J^2 + (-237301120/20449)*J^1)/(1)

theorem form_exact (J:ℕ):form (7/2) J 0 8=numerator J:=by
  unfold form numerator
  norm_num [sum_range_succ,Nat.choose,Nat.descFactorial_succ,Nat.descFactorial_zero,
    MellinOddKKDirichletNodeFunctional.B,poch,Nat.factorial]
  simp only [MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq0,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq1,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq2,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq3,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq4,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq5,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq6,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq7,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq8,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq9,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq10]
  simp only [MellinOddKKFifthRadialChargeThreeCoeffBankR0.c0,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c1,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c2,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c3,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c4,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c5,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c6,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c7,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c8,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c9,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c10]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (5-0) 8=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+8) 10:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 8 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X8
