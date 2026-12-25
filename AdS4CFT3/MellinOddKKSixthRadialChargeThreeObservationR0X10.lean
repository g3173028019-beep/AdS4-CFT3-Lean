import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR0
/-!
# Actual original regular observation at p=3, d=6, r=0, x=10

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X10
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(4096/1166341714062525)*J^24 + (65536/388780571354175)*J^23 + (11933696/12829758854687775)*J^22 + (-82622464/855317256979185)*J^21 + (-4299933952/1832822693526825)*J^20 + (-3814048256/475176253877325)*J^19 + (845421805568/1832822693526825)*J^18 + (123758859520/15551222854167)*J^17 + (439852458569936/12829758854687775)*J^16 + (-2098410149344064/4276586284895925)*J^15 + (-103605585521789704/12829758854687775)*J^14 + (-12492182042126792/285105752326395)*J^13 + (489354555505951991/12829758854687775)*J^12 + (8500596515690718806/4276586284895925)*J^11 + (12128681733572580467/986904527283675)*J^10 + (25523204904169872758/855317256979185)*J^9 + (-69520231366030179577/1832822693526825)*J^8 + (-682044062038450346978/1425528761631975)*J^7 + (-1951683206761885087171/1425528761631975)*J^6 + (-140865369344346964502/95035250775465)*J^5 + (8100537129192829708/10559472308385)*J^4 + (888636199230726952/301699208811)*J^3 + (13414420070047520/14366628991)*J^2 + (-132884150112000/100465937)*J^1

theorem form_exact (J:ℕ):form (7/2) J 0 10=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 10 0=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 0 10 0 (by decide)
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 10 1=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 0 10 1 (by decide)
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 10 2=129600*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 10 3=194400*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 10 4=5400*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(4*(J:ℚ)^2 + 76*(J:ℚ) + 397):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 10 5=13500*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(4*(J:ℚ)^2 + 76*(J:ℚ) + 373):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 10 6=1125*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(16*(J:ℚ)^4 + 608*(J:ℚ)^3 + 10376*(J:ℚ)^2 + 87400*(J:ℚ) + 287133)/22:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 10 7=1575*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(80*(J:ℚ)^4 + 3040*(J:ℚ)^3 + 46600*(J:ℚ)^2 + 336680*(J:ℚ) + 949641)/44:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 10 8=525*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(64*(J:ℚ)^6 + 3648*(J:ℚ)^5 + 113392*(J:ℚ)^4 + 2114016*(J:ℚ)^3 + 22923772*(J:ℚ)^2 + 133206948*(J:ℚ) + 320873553)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 10 9=675*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(448*(J:ℚ)^6 + 25536*(J:ℚ)^5 + 677264*(J:ℚ)^4 + 10371872*(J:ℚ)^3 + 94154340*(J:ℚ)^2 + 471455740*(J:ℚ) + 1004177031)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 10 10=45*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(256*(J:ℚ)^8 + 19456*(J:ℚ)^7 + 932096*(J:ℚ)^6 + 28546816*(J:ℚ)^5 + 557261024*(J:ℚ)^4 + 6958364224*(J:ℚ)^3 + 54059928784*(J:ℚ)^2 + 238641395664*(J:ℚ) + 457726923225)/73216:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I11:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 10 11=45*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(256*(J:ℚ)^8 + 19456*(J:ℚ)^7 + 752896*(J:ℚ)^6 + 18332416*(J:ℚ)^5 + 295673824*(J:ℚ)^4 + 3163714624*(J:ℚ)^3 + 21650442384*(J:ℚ)^2 + 85936936464*(J:ℚ) + 150600846825)/13312:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I12:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 10 12=(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(1024*(J:ℚ)^10 + 97280*(J:ℚ)^9 + 6631680*(J:ℚ)^8 + 293299200*(J:ℚ)^7 + 8566426752*(J:ℚ)^6 + 170948818560*(J:ℚ)^5 + 2358325001120*(J:ℚ)^4 + 22202450152000*(J:ℚ)^3 + 136465998803124*(J:ℚ)^2 + 494243649105660*(J:ℚ) + 800317205183925)/905216:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I12,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq8,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq9,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq10,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq11,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq12]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c8,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c9,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c10,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c11,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c12]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (6-0) 10=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+10) 12:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 10 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X10
