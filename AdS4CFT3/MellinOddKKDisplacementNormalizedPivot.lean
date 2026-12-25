import AdS4CFT3.MellinOddKKDisplacementNormalizedColumn
import AdS4CFT3.MellinOddKKDepthNormalizedPivot
/-!
# Exact physical projector with displacement-pruned shell arithmetic
The original even collinear pivot is unchanged; only dead marks
in the physical normalized Taylor observations are removed.
-/
namespace AdS4CFT3.MellinOddKKDisplacementNormalizedPivot
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKEvenBandPivot (pivot)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKRationalDescendantCollinearExpansion (base)
open MellinOddKKDisplacementNormalizedColumn (observed)
noncomputable section

def normalized (p i j d n:ℕ):ℚ:=
  let A:=a₀ (p:ℚ)+i;let J:=2*j;let s:=J-2*d
  if s≤n then kernel (A+d) s n*observed A J d (n-s) else 0

theorem normalized_exact (p i j d:ℕ):
    normalized p i j d=MellinOddKKDepthNormalizedPivot.normalized p i j d:=by
  funext n
  unfold normalized MellinOddKKDepthNormalizedPivot.normalized
  dsimp only
  rw [MellinOddKKDisplacementNormalizedColumn.exact]

def computed (p i j d l:ℕ):ℚ:=
  if j-d≤l ∧ l≤j then head₀ p i (2*j)*
    pivot (base p i d) (2*(j-d)) (normalized p i j d) (l-(j-d))
  else 0

theorem exact (p i j d l:ℕ) (hp:1<(p:ℚ)):
    computed p i j d l=transfer p i (2*j) d (2*l):=by
  rw [←MellinOddKKDepthNormalizedPivot.exact p i j d l hp]
  unfold computed MellinOddKKDepthNormalizedPivot.computed
  rw [normalized_exact]

#print axioms exact
end
end AdS4CFT3.MellinOddKKDisplacementNormalizedPivot
