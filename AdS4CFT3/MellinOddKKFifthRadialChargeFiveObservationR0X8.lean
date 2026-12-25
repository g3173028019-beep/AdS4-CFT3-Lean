import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveCoeffBankR0
/-!
# Actual original regular observation at p=5, d=5, r=0, x=8

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X8
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-7168/261831813360975)*J^20 + (-7168/4760578424745)*J^19 + (-2055424/94259452809951)*J^18 + (51683072/157099088016585)*J^17 + (33800222848/2356486320248775)*J^16 + (70147650944/471297264049755)*J^15 + (-85147225184/157099088016585)*J^14 + (-12561914746976/471297264049755)*J^13 + (-554591166703532/2356486320248775)*J^12 + (-47937927314956/157099088016585)*J^11 + (4697367008554339/471297264049755)*J^10 + (3036626332788013/36253635696135)*J^9 + (194015735377792706/785495440082925)*J^8 + (-133680690429592978/471297264049755)*J^7 + (-662543643767159119/157099088016585)*J^6 + (-602231624038778951/52366362672195)*J^5 + (-720534049628368136/87277271120325)*J^4 + (80812652591546764/5818484741355)*J^3 + (2214403733291792/129299660919)*J^2 + (-713127228800/100465937)*J^1

theorem form_exact (J:ℕ):form (9/2) J 0 8=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 8 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 8 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 8 2=1120*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 8 3=1680*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 8 4=420*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25)*(4*(J:ℚ)^2 + 80*(J:ℚ) + 439)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 8 5=350*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25)*(12*(J:ℚ)^2 + 240*(J:ℚ) + 1229)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 8 6=175*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25)*(16*(J:ℚ)^4 + 640*(J:ℚ)^3 + 11576*(J:ℚ)^2 + 103520*(J:ℚ) + 358449)/572:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 8 7=245*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25)*(80*(J:ℚ)^4 + 3200*(J:ℚ)^3 + 51640*(J:ℚ)^2 + 392800*(J:ℚ) + 1162317)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 8 8=49*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25)*(64*(J:ℚ)^6 + 3840*(J:ℚ)^5 + 126544*(J:ℚ)^4 + 2501760*(J:ℚ)^3 + 28679116*(J:ℚ)^2 + 175630320*(J:ℚ) + 443968551)/41184:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 8 9=7*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25)*(448*(J:ℚ)^6 + 26880*(J:ℚ)^5 + 751408*(J:ℚ)^4 + 12136320*(J:ℚ)^3 + 116095252*(J:ℚ)^2 + 611441040*(J:ℚ) + 1365425217)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 8 10=7*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 25)*(256*(J:ℚ)^8 + 20480*(J:ℚ)^7 + 1038080*(J:ℚ)^6 + 33612800*(J:ℚ)^5 + 692490848*(J:ℚ)^4 + 9114033920*(J:ℚ)^3 + 74528030320*(J:ℚ)^2 + 345641822400*(J:ℚ) + 694565681121)/2489344:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq0,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq1,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq2,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq3,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq4,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq5,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq6,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq7,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq8,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq9,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq10]
  simp only [numerator,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c0,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c1,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c2,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c3,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c4,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c5,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c6,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c7,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c8,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c9,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c10]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+0) (2*u-2*0) (5-0) 8=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-5)+8) 10:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 0 8 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X8
