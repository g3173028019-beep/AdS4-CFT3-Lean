import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenCoeffBankR0
/-!
# Actual original regular observation at p=7, d=4, r=0, x=6

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X6
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (100352/3232491522975)*J^15 + (1792256/3232491522975)*J^14 + (-1770752/3232491522975)*J^13 + (-4160096/27628132675)*J^12 + (-2119607488/1077497174325)*J^11 + (-16299729232/3232491522975)*J^10 + (344068883344/3232491522975)*J^9 + (3587777053183/3232491522975)*J^8 + (59765859236/17286050925)*J^7 + (-26579767822/3728363925)*J^6 + (-82124457122464/1077497174325)*J^5 + (-175793711682131/1077497174325)*J^4 + (5698370052/4225479115)*J^3 + (3714615851028/14366628991)*J^2 + (-1816117200/100465937)*J^1

theorem form_exact (J:ℕ):form (11/2) J 0 6=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 6 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 6 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 6 2=180*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 27)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 6 3=270*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 27)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 6 4=135*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 27)*(4*(J:ℚ)^2 + 84*(J:ℚ) + 481)/286:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 6 5=225*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 27)*(12*(J:ℚ)^2 + 252*(J:ℚ) + 1339)/572:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 6 6=15*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 27)*(4*(J:ℚ)^2 + 84*(J:ℚ) + 1001)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 6 7=105*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 27)*(16*(J:ℚ)^4 + 672*(J:ℚ)^3 + 11368*(J:ℚ)^2 + 90552*(J:ℚ) + 279253)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 6 8=7*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 27)*(64*(J:ℚ)^6 + 4032*(J:ℚ)^5 + 140080*(J:ℚ)^4 + 2919840*(J:ℚ)^3 + 35182876*(J:ℚ)^2 + 225706908*(J:ℚ) + 594751365)/622336:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq0,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq1,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq2,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq3,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq4,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq5,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq6,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq7,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq8]
  simp only [numerator,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c0,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c1,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c2,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c3,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c4,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c5,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c6,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c7,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c8]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((11/2:ℚ)+0) (2*u-2*0) (4-0) 6=
      numerator (2*u:ℕ)/poch (2*(11/2+(2*u:ℕ)-4)+6) 8:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(11/2:ℚ)) u 0 6 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X6
