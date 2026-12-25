import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR1
/-!
# Actual original regular observation at p=3, d=6, r=1, x=10

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X10
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-7168/261831813360975)*J^20 + (-7168/10473272534439)*J^19 + (130816/10473272534439)*J^18 + (2718464/4760578424745)*J^17 + (927473792/261831813360975)*J^16 + (-1055872384/10473272534439)*J^15 + (-19450821152/10473272534439)*J^14 + (-323195159392/52366362672195)*J^13 + (895197178988/6713636240025)*J^12 + (17983297092628/10473272534439)*J^11 + (302311282847/47390373459)*J^10 + (-140365160780873/4760578424745)*J^9 + (-12228671156865002/29092423706775)*J^8 + (-715391222770126/387898982757)*J^7 + (-24633617965347517/10473272534439)*J^6 + (221635229971953847/17455454224065)*J^5 + (701324134637373856/9697474568925)*J^4 + (66771327180534788/387898982757)*J^3 + (28389134450045936/129299660919)*J^2 + (6007123027978240/43099886973)*J^1 + (3021157171200/100465937)*J^0

theorem form_exact (J:ℕ):form (7/2) J 1 10=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 10 0=3628800:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 10 1=1814400:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 10 2=50400*(4*(J:ℚ)^2 + 72*(J:ℚ) + 335):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 10 3=75600*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 10 4=3150*(16*(J:ℚ)^4 + 576*(J:ℚ)^3 + 8888*(J:ℚ)^2 + 66672*(J:ℚ) + 193809)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 10 5=1575*(80*(J:ℚ)^4 + 2880*(J:ℚ)^3 + 40920*(J:ℚ)^2 + 270000*(J:ℚ) + 686917)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 10 6=525*(64*(J:ℚ)^6 + 3456*(J:ℚ)^5 + 97744*(J:ℚ)^4 + 1652544*(J:ℚ)^3 + 16283020*(J:ℚ)^2 + 85848408*(J:ℚ) + 186657471)/572:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 10 7=525*(448*(J:ℚ)^6 + 24192*(J:ℚ)^5 + 596848*(J:ℚ)^4 + 8422848*(J:ℚ)^3 + 70065268*(J:ℚ)^2 + 319936680*(J:ℚ) + 617908005)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 10 8=35*(256*(J:ℚ)^8 + 18432*(J:ℚ)^7 + 808704*(J:ℚ)^6 + 22768128*(J:ℚ)^5 + 409563744*(J:ℚ)^4 + 4706909568*(J:ℚ)^3 + 33561900656*(J:ℚ)^2 + 135460477152*(J:ℚ) + 236394789345)/18304:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 10 9=315*(256*(J:ℚ)^8 + 18432*(J:ℚ)^7 + 665344*(J:ℚ)^6 + 15026688*(J:ℚ)^5 + 224163424*(J:ℚ)^4 + 2212875648*(J:ℚ)^3 + 13930544496*(J:ℚ)^2 + 50685327072*(J:ℚ) + 81059037345)/36608:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 10 10=7*(1024*(J:ℚ)^10 + 92160*(J:ℚ)^9 + 5794560*(J:ℚ)^8 + 238049280*(J:ℚ)^7 + 6464418432*(J:ℚ)^6 + 119763982080*(J:ℚ)^5 + 1530800140640*(J:ℚ)^4 + 13321493032320*(J:ℚ)^3 + 75477436589844*(J:ℚ)^2 + 251151582125160*(J:ℚ) + 372124981832175)/2489344:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq10]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c10]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+1) (2*u-2*1) (6-1) 10=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+10) 10:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 1 10 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X10
