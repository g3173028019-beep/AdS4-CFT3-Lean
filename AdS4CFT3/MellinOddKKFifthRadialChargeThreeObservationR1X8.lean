import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR1
import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=1, x=8

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X8
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((1792/479643053175)*J^16 + (7168/95928610635)*J^15 + (-159488/159881017725)*J^14 + (-1598464/43603913925)*J^13 + (-18789344/95928610635)*J^12 + (523870592/159881017725)*J^11 + (2129741488/43603913925)*J^10 + (77524084288/479643053175)*J^9 + (-69382964609/53293672575)*J^8 + (-6826850355892/479643053175)*J^7 + (-23155398905114/479643053175)*J^6 + (9104330704/1118049075)*J^5 + (31856476412551/53293672575)*J^4 + (2830803290476/1366504425)*J^3 + (39845519308/11962665)*J^2 + (199821665008/78953589)*J^1 + (513802240/797511)*J^0)/(1)

theorem form_exact (J:ℕ):form (7/2) J 1 8=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 8 0=40320:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 8 1=20160:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 8 2=560*(4*(J:ℚ)^2 + 64*(J:ℚ) + 267):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 8 3=840*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 8 4=35*(16*(J:ℚ)^4 + 512*(J:ℚ)^3 + 7256*(J:ℚ)^2 + 50560*(J:ℚ) + 135465)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 8 5=35*(80*(J:ℚ)^4 + 2560*(J:ℚ)^3 + 32760*(J:ℚ)^2 + 196480*(J:ℚ) + 455037)/22:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 8 6=35*(64*(J:ℚ)^6 + 3072*(J:ℚ)^5 + 81424*(J:ℚ)^4 + 1294848*(J:ℚ)^3 + 11878252*(J:ℚ)^2 + 57865920*(J:ℚ) + 115533891)/3432:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 8 7=35*(448*(J:ℚ)^6 + 21504*(J:ℚ)^5 + 482608*(J:ℚ)^4 + 6268416*(J:ℚ)^3 + 48142612*(J:ℚ)^2 + 202805568*(J:ℚ) + 360186849)/6864:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 8 8=7*(256*(J:ℚ)^8 + 16384*(J:ℚ)^7 + 686848*(J:ℚ)^6 + 18288640*(J:ℚ)^5 + 307226464*(J:ℚ)^4 + 3280792576*(J:ℚ)^3 + 21682623792*(J:ℚ)^2 + 80928264960*(J:ℚ) + 130176889425)/329472:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq0,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq1,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq2,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq3,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq4,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq5,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq6,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq7,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq8]
  simp only [numerator,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c0,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c1,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c2,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c3,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c4,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c5,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c6,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c7,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c8]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+1) (2*u-2*1) (5-1) 8=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+8) 8:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 1 8 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X8
