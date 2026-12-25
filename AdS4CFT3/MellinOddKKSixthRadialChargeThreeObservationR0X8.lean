import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR0
/-!
# Actual original regular observation at p=3, d=6, r=0, x=8

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X8
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(4096/1166341714062525)*J^24 + (16384/129593523784725)*J^23 + (-4655104/12829758854687775)*J^22 + (-64817152/855317256979185)*J^21 + (-13112686336/12829758854687775)*J^20 + (8083188224/1425528761631975)*J^19 + (3265464037376/12829758854687775)*J^18 + (15403023616/8145878637897)*J^17 + (-14963303886928/1832822693526825)*J^16 + (-899395734891008/4276586284895925)*J^15 + (-1042729444260808/986904527283675)*J^14 + (215780791409368/95035250775465)*J^13 + (581456172161927519/12829758854687775)*J^12 + (71125642908810158/475176253877325)*J^11 + (-3079338404322979429/12829758854687775)*J^10 + (-2296929979236905206/855317256979185)*J^9 + (-51598202354259796111/12829758854687775)*J^8 + (18376635600500221294/1425528761631975)*J^7 + (183572614839476181587/4276586284895925)*J^6 + (-5486992375495102/1508496044055)*J^5 + (-2941444058179534196/22627440660825)*J^4 + (-46659409267512136/646498304595)*J^3 + (1629827752835296/14366628991)*J^2 + (4349591043840/100465937)*J^1

theorem form_exact (J:ℕ):form (7/2) J 0 8=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 8 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 8 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 8 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 8 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 8 4=120*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 8 5=300*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 8 6=75*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(4*(J:ℚ)^2 + 68*(J:ℚ) + 357)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 8 7=525*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(4*(J:ℚ)^2 + 68*(J:ℚ) + 313)/22:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 8 8=175*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(16*(J:ℚ)^4 + 544*(J:ℚ)^3 + 9608*(J:ℚ)^2 + 84728*(J:ℚ) + 284637)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 8 9=315*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(80*(J:ℚ)^4 + 2720*(J:ℚ)^3 + 39720*(J:ℚ)^2 + 282200*(J:ℚ) + 790449)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 8 10=7*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(64*(J:ℚ)^6 + 3264*(J:ℚ)^5 + 107632*(J:ℚ)^4 + 2087328*(J:ℚ)^3 + 22946236*(J:ℚ)^2 + 133902540*(J:ℚ) + 322410825)/18304:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I11:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 8 11=(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(448*(J:ℚ)^6 + 22848*(J:ℚ)^5 + 585424*(J:ℚ)^4 + 8899296*(J:ℚ)^3 + 80706052*(J:ℚ)^2 + 404102580*(J:ℚ) + 859387275)/3328:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I12:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 8 12=(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(256*(J:ℚ)^8 + 17408*(J:ℚ)^7 + 903424*(J:ℚ)^6 + 28466432*(J:ℚ)^5 + 558980320*(J:ℚ)^4 + 6990255296*(J:ℚ)^3 + 54334669776*(J:ℚ)^2 + 239823840240*(J:ℚ) + 459219468825)/905216:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I12,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq8,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq9,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq10,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq11,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq12]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c8,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c9,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c10,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c11,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c12]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (6-0) 8=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+8) 12:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 8 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X8
