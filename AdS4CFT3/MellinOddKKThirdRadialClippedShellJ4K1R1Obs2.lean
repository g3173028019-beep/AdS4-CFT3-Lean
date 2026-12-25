import AdS4CFT3.MellinOddKKPrunedShellNormalizedReadout
/-! Original clipped d=3, J=4, r=1, x=2: one actual normalized shell observation. -/
namespace AdS4CFT3.MellinOddKKThirdRadialClippedShellJ4K1R1Obs2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed)
open MellinOddKKFactoredLiveMark (angular live)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section
def val (A:ℚ):ℚ:=(A+3)*(2*A^2-9)/(2*(A+1)^3*(A+2)*(2*A+9))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem exact {A:ℚ} (hA:1/2<A):observed (A+1) 2 2 2=val A:=by
  have A0:0<A:=by linarith
  unfold observed angular live coeff delta profile B val
  norm_num [poch,sum_range_succ,Nat.descFactorial_succ,Nat.choose_succ_succ]
  field_simp (disch:=first | positivity | linarith) <;> ring
#print axioms exact
end
end AdS4CFT3.MellinOddKKThirdRadialClippedShellJ4K1R1Obs2
