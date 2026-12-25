import AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR0
import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=0, x=6

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X6
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-1024/2611389956175)*J^20 + (-2048/174092663745)*J^19 + (256/47479817385)*J^18 + (15104/3868725861)*J^17 + (808116352/18279729693225)*J^16 + (-3057664/27081081027)*J^15 + (-52668832/10071476415)*J^14 + (-654052064/22157248113)*J^13 + (1357501784852/18279729693225)*J^12 + (185193203704/135405405135)*J^11 + (13366154572321/3655945938645)*J^10 + (-110417138809/9027027009)*J^9 + (-1387201683286088/18279729693225)*J^8 + (-2855747866858/110786240565)*J^7 + (594392098898911/1218648646215)*J^6 + (17047072570085/27081081027)*J^5 + (-278075551092058/225675675225)*J^4 + (-1815474625684/921125205)*J^3 + (22536720600/20469449)*J^2 + (290754720/265837)*J^1)/(1)

theorem form_exact (J:ℕ):form (7/2) J 0 6=numerator J:=by
  unfold form numerator
  norm_num [sum_range_succ,Nat.choose,Nat.descFactorial_succ,Nat.descFactorial_zero,
    MellinOddKKDirichletNodeFunctional.B,poch,Nat.factorial]
  simp only [MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq0,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq1,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq2,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq3,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq4,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq5,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq6,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq7,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq8,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq9,MellinOddKKFifthRadialChargeThreeCoeffBankR0.eq10]
  simp only [MellinOddKKFifthRadialChargeThreeCoeffBankR0.c0,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c1,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c2,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c3,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c4,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c5,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c6,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c7,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c8,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c9,MellinOddKKFifthRadialChargeThreeCoeffBankR0.c10]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (5-0) 6=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+6) 10:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 6 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X6
