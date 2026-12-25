import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR1
/-!
# Actual original regular observation at p=3, d=6, r=1, x=8

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X8
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-7168/261831813360975)*J^20 + (-7168/17455454224065)*J^19 + (6883072/471297264049755)*J^18 + (52435712/157099088016585)*J^17 + (-115520384/181268178480675)*J^16 + (-1902662272/27723368473515)*J^15 + (-76546773856/157099088016585)*J^14 + (16297240736/5544673694703)*J^13 + (127371025655188/2356486320248775)*J^12 + (41194887244/236951867295)*J^11 + (-103382763353569/94259452809951)*J^10 + (-265231226261939/27723368473515)*J^9 + (-343997624996648/23802892123725)*J^8 + (2519553658273022/27723368473515)*J^7 + (59254107120846757/157099088016585)*J^6 + (15167639159953/236951867295)*J^5 + (-59698083403260022/29092423706775)*J^4 + (-3634453282629596/1163696948271)*J^3 + (867969058969208/387898982757)*J^2 + (1024904038436320/129299660919)*J^1 + (5646686617600/1306057181)*J^0

theorem form_exact (J:ℕ):form (7/2) J 1 8=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 8 0=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 8 0 (by decide)
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 8 1=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 8 1 (by decide)
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 8 2=1120*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 8 3=1680*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 8 4=420*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 64*(J:ℚ) + 295)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 8 5=350*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21)*(12*(J:ℚ)^2 + 192*(J:ℚ) + 797)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 8 6=175*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21)*(16*(J:ℚ)^4 + 512*(J:ℚ)^3 + 8120*(J:ℚ)^2 + 64384*(J:ℚ) + 192849)/572:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 8 7=245*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21)*(80*(J:ℚ)^4 + 2560*(J:ℚ)^3 + 34360*(J:ℚ)^2 + 222080*(J:ℚ) + 558957)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 8 8=49*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21)*(64*(J:ℚ)^6 + 3072*(J:ℚ)^5 + 91984*(J:ℚ)^4 + 1632768*(J:ℚ)^3 + 16413772*(J:ℚ)^2 + 87180480*(J:ℚ) + 189316215)/41184:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 8 9=7*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21)*(448*(J:ℚ)^6 + 21504*(J:ℚ)^5 + 509488*(J:ℚ)^4 + 7128576*(J:ℚ)^3 + 59268244*(J:ℚ)^2 + 270715200*(J:ℚ) + 521024625)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 8 10=7*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21)*(256*(J:ℚ)^8 + 16384*(J:ℚ)^7 + 780032*(J:ℚ)^6 + 22761472*(J:ℚ)^5 + 413199968*(J:ℚ)^4 + 4763536384*(J:ℚ)^3 + 34010418544*(J:ℚ)^2 + 137237026560*(J:ℚ) + 238550011425)/2489344:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq10]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c10]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+1) (2*u-2*1) (6-1) 8=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+8) 10:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 1 8 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X8
