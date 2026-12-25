import AdS4CFT3.MellinOddKKShiftedBetaFourTilt
import AdS4CFT3.MellinOddKKPhysicalTopFiveMarks
/-!
# Bounded actual observations through displacement four, arbitrary depth

For M≥2D≥4, the genuine five upper original marks determine
every x≤4 observation. Each of the at most five retained
marks is the true top mark times its closed physical ratio,
and each beta tilt is a closed parity-specific rising product.
No angular sum over the large spin remains.
-/
namespace AdS4CFT3.MellinOddKKLowTiltFivePhysicalMark
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKGeneralObservationDifference (mark)
open MellinOddKKShiftedBetaFourTilt (small)
open MellinOddKKNewtonTopThreeRatios (numerator)
open MellinOddKKNewtonTopFiveRatios (R3 R4)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

def markRatio (z M D:ℚ):ℕ→ℚ
  | 0=>1
  | 1=> -D
  | 2=>numerator z M D/((M-2*D+1)*(M-2*D+2))
  | 3=>R3 z M D/((M-2*D+1)*(M-2*D+2)*(M-2*D+3))
  | 4=>R4 z M D/((M-2*D+1)*(M-2*D+2)*(M-2*D+3)*(M-2*D+4))
  | _=>0

theorem ratio_exact {z:ℚ} (hz:0<z) (M D h:ℕ) (H:2*D≤M) (D2:2≤D) (H4:h≤4):
    coeff M D (2*D-h) z=markRatio z M D h*coeff M D (2*D) z:=by
  interval_cases h
  · simp [markRatio]
  · exact MellinOddKKPhysicalTopThreeMarks.mark_one hz M D H (by omega)
  · exact MellinOddKKPhysicalTopThreeMarks.mark_two hz M D H (by omega)
  · exact MellinOddKKPhysicalTopFiveMarks.mark_three hz M D H D2
  · exact MellinOddKKPhysicalTopFiveMarks.mark_four hz M D H D2

def factor (z:ℚ) (M D x h:ℕ):ℚ:=
    let a:=z+D+(M-2*D:ℕ)
    markRatio z M D h*(x.descFactorial h:ℚ)/poch (2*a+x) h*
      small (z-1/2) (a+h) (2*D-h) (x-h)

theorem factor_exact {z:ℚ} (hz:1/2<z) (M D x h:ℕ) (MD:2*D≤M) (D2:2≤D)
    (X:x≤4) (H:h≤x):mark z M D x h=coeff M D (2*D) z*factor z M D x h:=by
  unfold mark factor
  dsimp only
  let a:=z+D+(M-2*D:ℕ)
  have A:0<a+h:=by unfold a;positivity
  have E:a+(h:ℚ)+((x-h:ℕ):ℚ)=a+x:=by rw [Nat.cast_sub H];ring
  change coeff M D (2*D-h) z*(x.descFactorial h:ℚ)/poch (2*a+x) h*
    MellinOddKKBetaShiftedDifference.shifted (z-1/2) (a+x) (a+h) (2*D-h)=_
  rw [ratio_exact (by linarith:0<z) M D h MD D2 (by omega),
    ←E,MellinOddKKShiftedBetaFourTilt.exact (by linarith:0<z-1/2) A (2*D-h) (x-h) (by omega)]
  ring

def observationFactor (z:ℚ) (M D x:ℕ):ℚ:=
    ∑u∈range (min x (2*D)+1),factor z M D x (2*D-(2*D-x+u))

theorem observed_exact {z:ℚ} (hz:1/2<z) (m D x:ℕ) (HD:D≤m) (D2:2≤D) (X:x≤4):
    observed z (2*m) D x=coeff (2*m) D (2*D) z*observationFactor z (2*m) D x:=by
  rw [MellinOddKKGeneralObservationDifference.exact hz m D x HD]
  unfold observationFactor
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  have U:u≤min x (2*D):=by have:=mem_range.mp hu;omega
  rw [factor_exact hz _ _ _ _ (by omega) D2 X (by omega)]

#print axioms observed_exact
end
end AdS4CFT3.MellinOddKKLowTiltFivePhysicalMark
