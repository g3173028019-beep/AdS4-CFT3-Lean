import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveCoeffBankR1
/-!
# Actual original regular observation at p=5, d=5, r=1, x=4

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X4
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (28672/3232491522975)*J^15 + (-512768/3232491522975)*J^14 + (-10352384/3232491522975)*J^13 + (25566496/3232491522975)*J^12 + (1110324544/3232491522975)*J^11 + (1180719728/3232491522975)*J^10 + (-50993142352/3232491522975)*J^9 + (-106669300273/3232491522975)*J^8 + (70444224748/190146560175)*J^7 + (2650856186918/3232491522975)*J^6 + (-1177550869648/248653194075)*J^5 + (-614986592717/71833144955)*J^4 + (11449368089252/359165724775)*J^3 + (11693614635108/359165724775)*J^2 + (-6481540536912/71833144955)*J^1 + (-10469523456/14366628991)*J^0

theorem form_exact (J:ℕ):form (9/2) J 1 4=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 4 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 4 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 4 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 4 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 4 4=9*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)/286:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 4 5=45*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)/572:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 4 6=3*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(4*(J:ℚ)^2 + 60*(J:ℚ) + 305)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 4 7=21*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(4*(J:ℚ)^2 + 60*(J:ℚ) + 245)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 4 8=7*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(16*(J:ℚ)^4 + 480*(J:ℚ)^3 + 8776*(J:ℚ)^2 + 77640*(J:ℚ) + 244045)/622336:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq0,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq1,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq2,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq3,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq4,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq5,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq6,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq7,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq8]
  simp only [numerator,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c0,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c1,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c2,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c3,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c4,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c5,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c6,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c7,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c8]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+1) (2*u-2*1) (5-1) 4=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-5)+4) 8:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 1 4 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X4
