import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR0
/-!
# Actual original regular observation at p=3, d=6, r=0, x=4

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X4
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(4096/1166341714062525)*J^24 + (16384/388780571354175)*J^23 + (-2048/1167934351815)*J^22 + (-456704/18513360540675)*J^21 + (3716356352/12829758854687775)*J^20 + (21503901184/4276586284895925)*J^19 + (-51330424832/2565951770937555)*J^18 + (-126714774272/251563899111525)*J^17 + (25347887632/58053207487275)*J^16 + (798994483328/27951544345725)*J^15 + (2742786616376/150938339466915)*J^14 + (-246753222448552/251563899111525)*J^13 + (-1036346659804289/754691697334575)*J^12 + (5252183462102062/251563899111525)*J^11 + (5487170373458663/150938339466915)*J^10 + (-23129067212636914/83854633037175)*J^9 + (-6306245100687758503/12829758854687775)*J^8 + (104267603385888574/46995453680175)*J^7 + (198447050498930657/57021150465279)*J^6 + (-448031898161653846/43197841261575)*J^5 + (-169817980658026604/14399280420525)*J^4 + (37815713308778072/1508496044055)*J^3 + (205652396062272/14366628991)*J^2 + (-18764865302400/845095823)*J^1

theorem form_exact (J:ℕ):form (7/2) J 0 4=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 4 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 4 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 4 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 4 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 4 4=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 4 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 4 6=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 4 7=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 4 8=5*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 4 9=45*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 4 10=3*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(4*(J:ℚ)^2 + 52*(J:ℚ) + 325)/36608:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I11:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 4 11=3*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(4*(J:ℚ)^2 + 52*(J:ℚ) + 225)/6656:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I12:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 4 12=(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(16*(J:ℚ)^4 + 416*(J:ℚ)^3 + 9224*(J:ℚ)^2 + 84760*(J:ℚ) + 284925)/905216:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I12,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq8,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq9,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq10,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq11,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq12]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c8,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c9,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c10,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c11,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c12]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (6-0) 4=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+4) 12:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 4 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X4
