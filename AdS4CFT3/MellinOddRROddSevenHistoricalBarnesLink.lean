import AdS4CFT3.MellinOddRROddSevenClosedReadout
import AdS4CFT3.MellinOddGravityBarnes
/-!
# Historical named Barnes theorem to the actual first-odd RR readout

The only analytic premise of ClosedReadout is the existing
kernel-checked generic resolvent theorem from the historical
Einstein lane. This module writes its exact named
specialization in the current physical coordinates.
It deliberately imports the original theorem, rather than
copying a version of its proof or treating the source
normalization as a fresh physical assumption.
-/
namespace AdS4CFT3.MellinOddRROddSevenHistoricalBarnesLink
open Real MeasureTheory
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRROddAnalyticInputs (BarnesInput barnesKernel)
noncomputable section

theorem rising_eq (x:ℚ) (j:ℕ):MellinOddKKSource.rising j (x:ℝ)=(poch x j:ℝ):=by
  induction j with
  | zero=>simp [MellinOddKKSource.rising,poch]
  | succ j ih=>rw [MellinOddKKSource.rising,poch,ih];push_cast;ring

theorem coefficient (n k j:ℕ):
    MellinOddGravityBarnes.coef (7/4) (7/4+(n:ℝ)) (7/4) (7/4) ((k:ℝ)+4) j=
      Gamma (7/2+(j:ℝ))^2*Gamma (7/2+(n:ℝ))^2/
        (Gamma (7+(n:ℝ)+j)*(poch ((k:ℚ)+4) (j+1):ℝ)):=by
  unfold MellinOddGravityBarnes.coef BarnesFirst.val
  rw [show (k:ℝ)+4=((k:ℚ)+4:ℚ) by push_cast;rfl,rising_eq]
  rw [show (7/4:ℝ)+j+7/4=7/2+j by ring,
    show (7/4:ℝ)+n+7/4=7/2+n by ring,
    show (7/4:ℝ)+j+(7/4+n)+7/4+7/4=7+n+j by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem kernel (n k:ℕ):MellinOddGravityResolvent.U (7/4) (7/4+(n:ℝ))
    (7/4) (7/4) ((k:ℝ)+4) 0=barnesKernel n k:=by
  funext y
  unfold MellinOddGravityResolvent.U BarnesFirst.P MellinOddGravityResolvent.den
    BarnesAsym.G BarnesProfile.z barnesKernel
  simp only [Nat.cast_zero,add_zero,MellinOddKKSource.rising,Complex.ofReal_one,one_mul]
  push_cast
  ring

theorem actual :BarnesInput:=by
  intro n k
  have B:=MellinOddGravityBarnes.measure
    (a:=7/4) (b:=7/4+(n:ℝ)) (c:=7/4) (d:=7/4) (x:=(k:ℝ)+4)
    (by norm_num) (by positivity) (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  simp only [coefficient,kernel,BarnesFirst.B] at B
  push_cast at B
  exact B

theorem all_even:=MellinOddRROddSevenClosedReadout.all_even actual

#print axioms all_even
end
end AdS4CFT3.MellinOddRROddSevenHistoricalBarnesLink
