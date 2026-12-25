import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR0
/-!
# Actual original regular observation at p=3, d=6, r=0, x=9

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X9
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(4096/1166341714062525)*J^24 + (8192/55540081622025)*J^23 + (600064/2565951770937555)*J^22 + (-371482624/4276586284895925)*J^21 + (-20819815168/12829758854687775)*J^20 + (72514048/129593523784725)*J^19 + (916178392576/2565951770937555)*J^18 + (1675755746816/388780571354175)*J^17 + (57063842188112/12829758854687775)*J^16 + (-1513070370139936/4276586284895925)*J^15 + (-688409167172504/197380905456735)*J^14 + (-4326254485233376/475176253877325)*J^13 + (959760042842891387/12829758854687775)*J^12 + (3124383770469666814/4276586284895925)*J^11 + (164605363027288265/73312907741073)*J^10 + (-5757665201875246414/4276586284895925)*J^9 + (-53205530546889727549/1832822693526825)*J^8 + (-99678185099840407442/1425528761631975)*J^7 + (3612996174166037473/285105752326395)*J^6 + (145638675848295840494/475176253877325)*J^5 + (18921837792560905292/52797361541925)*J^4 + (-18339194707194056/88735061415)*J^3 + (-6039387816240544/14366628991)*J^2 + (4697662636800/100465937)*J^1

theorem form_exact (J:ℕ):form (7/2) J 0 9=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 9 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 9 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 9 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 9 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 9 4=1080*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 9 5=2700*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 9 6=225*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(4*(J:ℚ)^2 + 72*(J:ℚ) + 539)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 9 7=1575*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(4*(J:ℚ)^2 + 72*(J:ℚ) + 407)/22:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 9 8=315*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(16*(J:ℚ)^4 + 576*(J:ℚ)^3 + 12248*(J:ℚ)^2 + 127152*(J:ℚ) + 519849)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 9 9=945*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(48*(J:ℚ)^4 + 1728*(J:ℚ)^3 + 28424*(J:ℚ)^2 + 231696*(J:ℚ) + 767899)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 9 10=9*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(64*(J:ℚ)^6 + 3456*(J:ℚ)^5 + 131344*(J:ℚ)^4 + 2862144*(J:ℚ)^3 + 35539180*(J:ℚ)^2 + 236504088*(J:ℚ) + 663229875)/18304:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I11:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 9 11=9*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(64*(J:ℚ)^6 + 3456*(J:ℚ)^5 + 97744*(J:ℚ)^4 + 1652544*(J:ℚ)^3 + 16807180*(J:ℚ)^2 + 95283288*(J:ℚ) + 233236575)/3328:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I12:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 9 12=(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(256*(J:ℚ)^8 + 18432*(J:ℚ)^7 + 1075968*(J:ℚ)^6 + 37200384*(J:ℚ)^5 + 805162848*(J:ℚ)^4 + 11155059072*(J:ℚ)^3 + 96735423536*(J:ℚ)^2 + 480490420320*(J:ℚ) + 1049401235025)/905216:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I12,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq8,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq9,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq10,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq11,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq12]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c8,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c9,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c10,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c11,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c12]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (6-0) 9=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+9) 12:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 9 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X9
