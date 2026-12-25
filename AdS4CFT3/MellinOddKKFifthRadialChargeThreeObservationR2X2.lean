import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR2
import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=2, x=2

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-64/657946575)*J^12 + (256/219315525)*J^11 + (400/26317863)*J^10 + (-45296/219315525)*J^9 + (-140132/219315525)*J^8 + (922728/73105175)*J^7 + (-108331/59813325)*J^6 + (-462113/1533675)*J^5 + (57164377/131589315)*J^4 + (97902847/43863105)*J^3 + (-161307776/73105175)*J^2 + (-109075188/14621035)*J^1 + (-8585136/2924207)*J^0)/(1)

theorem form_exact (J:ℕ):form (7/2) J 2 2=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 2 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 2 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 2 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 2 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 2 4=3*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 2 5=15*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 2 6=(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(4*(J:ℚ)^2 + 36*(J:ℚ) + 161)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq0,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq1,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq2,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq3,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq4,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq5,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq6]
  simp only [numerator,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c0,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c1,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c2,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c3,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c4,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c5,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c6]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+2) (2*u-2*2) (5-2) 2=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+2) 6:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 2 2 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X2
