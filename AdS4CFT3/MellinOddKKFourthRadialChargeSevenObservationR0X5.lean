import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenCoeffBankR0
/-!
# Actual original regular observation at p=7, d=4, r=0, x=5

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X5
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (7168/248653194075)*J^15 + (1491712/3232491522975)*J^14 + (-1097728/1077497174325)*J^13 + (-123048736/1077497174325)*J^12 + (-3902942848/3232491522975)*J^11 + (-1110306128/1077497174325)*J^10 + (210911871488/3232491522975)*J^9 + (56715075695/129299660919)*J^8 + (26587203124/63382186725)*J^7 + (-334460363078/63382186725)*J^6 + (-48198186103304/3232491522975)*J^5 + (46540817370791/3232491522975)*J^4 + (4861593373452/71833144955)*J^3 + (-191882861756/14366628991)*J^2 + (-4968464400/100465937)*J^1

theorem form_exact (J:ℕ):form (11/2) J 0 5=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 5 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 5 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 5 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 5 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 5 4=45*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25)*(2*(J:ℚ) + 27)/286:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 5 5=225*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25)*(2*(J:ℚ) + 27)/572:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 5 6=5*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25)*(2*(J:ℚ) + 27)*(4*(J:ℚ)^2 + 80*(J:ℚ) + 679)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 5 7=35*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25)*(2*(J:ℚ) + 27)*(4*(J:ℚ)^2 + 80*(J:ℚ) + 499)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 5 8=7*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25)*(2*(J:ℚ) + 27)*(16*(J:ℚ)^4 + 640*(J:ℚ)^3 + 15320*(J:ℚ)^2 + 178400*(J:ℚ) + 805449)/622336:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq0,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq1,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq2,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq3,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq4,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq5,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq6,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq7,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq8]
  simp only [numerator,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c0,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c1,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c2,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c3,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c4,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c5,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c6,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c7,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c8]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((11/2:ℚ)+0) (2*u-2*0) (4-0) 5=
      numerator (2*u:ℕ)/poch (2*(11/2+(2*u:ℕ)-4)+5) 8:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(11/2:ℚ)) u 0 5 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X5
