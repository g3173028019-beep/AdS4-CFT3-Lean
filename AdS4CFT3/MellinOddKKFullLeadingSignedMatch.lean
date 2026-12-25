import AdS4CFT3.MellinOddKKLeadingSourceInterface
import AdS4CFT3.MellinOddKKRationalLeadingWardColumn
import AdS4CFT3.MellinOddKKAllSpinWardRay
import AdS4CFT3.MellinOddKKLeadingContourAmputation
/-!
# Source, full leading primary, and independently normalized ACR product

This named adapter uses the archived all-spin contour, finite collinear
inverse and absolute head together with the original four-leg/Barnes
kernel. The minus sign is the odd-sector Einstein ancillary convention
in the previous archive; it is not imposed on all supermultiplets.
-/
namespace AdS4CFT3.MellinOddKKFullLeadingSignedMatch
open Finset
open MellinOddKKChargeReadout (a₀ source₀ spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSeventhSpinCandidates (lead)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKPublishedSpinTree (leading)
open MellinOddKKThresholdProjectorRay (project ray)
open MellinOddKKLeadingBarnesContour (rise)
noncomputable section

theorem same_expansion (A:ℚ) (v:ℕ→ℚ):
    MellinOddKKCollinearSourceRecovery.expand A v=MellinOddGravityCollinear.expand A v:=by
  funext n;unfold MellinOddKKCollinearSourceRecovery.expand MellinOddGravityCollinear.expand
  apply sum_congr rfl;intro j hj
  simp only [MellinOddKKPhysicalCollinearKernel.kernel,if_pos (by have:=mem_range.mp hj;omega:j≤n),
    MellinOddGravityCollinear.kernel,rise,MellinEvenKKR4Sum.f]

theorem inverse_source (p:ℚ):MellinOddGravityThresholdU.inv (a₀ p) (source₀ p 0)=project p:=by
  funext J
  simp only [MellinOddGravityThresholdU.inv,MellinOddGravityThresholdU.anti,
    MellinOddKKThresholdProjectorRay.anti,project,rise,MellinEvenKKR4Sum.f]

theorem all {p:ℚ} (hp:1<p) (l:ℕ):spectrum p 0 l=lead p (2*l):=by
  apply MellinOddKKLeadingSourceInterface.all (MellinOddGravityThresholdU.inv (a₀ p)) (lead p)
  · intro v;funext j;rw [same_expansion]
    exact MellinOddGravityCollinear.inverse (MellinOddKKThresholdProjectorRay.aPos hp).le v j
  · intro j;rw [inverse_source];exact MellinOddKKAllSpinWardRay.odd hp j
  · intro j;rw [inverse_source,MellinOddKKAllSpinWardRay.all hp]
    exact MellinOddKKLeadingContourAmputation.even_ray hp j
  · intro j;exact MellinOddKKUndividedWardScore.no_head_zero hp 0 (2*j)
  · intro J n;simpa only [Nat.cast_zero,add_zero] using MellinOddKKRationalLeadingWardColumn.physical hp 0 J n

theorem absolute (b l:ℕ):
    gravity b*spectrum (oddCharge b) 0 l= -leading b (2*l):=by
  have h:=MellinOddKKRegularChargeContinuation.odd_regular b
  rw [all h,MellinOddKKPublishedRadialTransfer.published_leading,neg_neg]

#print axioms all
#print axioms absolute
end
end AdS4CFT3.MellinOddKKFullLeadingSignedMatch
