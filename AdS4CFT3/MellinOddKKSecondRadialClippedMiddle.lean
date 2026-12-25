import AdS4CFT3.MellinOddKKSecondRadialMiddleWaveForms
import AdS4CFT3.MellinOddKKDepthNormalizedPivot
/-!
# Exceptional clipped second-depth transfer from spin two to scalar

Here the lowest allowed spin is zero and only two radial shells
exist. This evaluates the actual clipped observation, retaining
the correct reduced angular support and absolute normalization.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialClippedMiddle
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKDepthNormalizedColumn (observation)
open MellinOddKKClippedRadialNormalizer (clipped rawZero)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKMarkedScalarAtDepth (angular scalarMark)
open MellinOddKKSecondRadialMarkedCoefficients (jzero jone jtwo)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKDepthNormalizedPivot (computed normalized)
open MellinOddKKEvenBandPivot (pivot)
open MellinOddKKPhysicalCollinearKernel (kernel)
noncomputable section

set_option maxHeartbeats 3000000 in
theorem obs {A:ℚ} (hA:1/2<A):
    observation A 2 2 0=middle A 2:=by
  have A0:0<A:=by linarith
  unfold observation clipped
  rw [ite_eq_right (by decide)]
  unfold rawZero radialFactor scaleFactor angular scalarMark
  norm_num [sum_range_succ,coeff,delta,profile,poch,B,Nat.descFactorial_succ]
  unfold middle
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem actual (p i:ℕ) (hp:1<(p:ℚ)):
    transfer p i 2 2 0=head₀ p i 2*middle (a₀ p+i) 2:=by
  rw [←MellinOddKKDepthNormalizedPivot.exact p i 1 2 0 hp]
  unfold computed
  rw [ite_eq_left (by decide),show (0:ℕ)-(1-2)=0 by decide,pivot]
  simp only [Nat.mul_zero,Nat.add_zero,Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
  unfold normalized
  change head₀ p i 2*(if (0:ℕ)≤0 then kernel (a₀ p+i+2) 0 0*observation (a₀ p+i) 2 2 0 else 0)=_
  rw [ite_eq_left (by decide),show kernel (a₀ p+i+2) 0 0=1 by simp [kernel,poch],one_mul,obs (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i])]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSecondRadialClippedMiddle
