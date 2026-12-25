import AdS4CFT3.MellinOddKKMarkedDisplacementPruning
import AdS4CFT3.MellinOddKKDepthNormalizedColumn
/-!
# Exact original normalized column with dead-mark elimination

Both radial clipping and the displacement clipping are inherited
from the original absolute descendant band. No finite polynomial
is replaced by a truncated approximation.
-/
namespace AdS4CFT3.MellinOddKKDisplacementNormalizedColumn
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKMarkedDisplacementPruning (pruned)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKDepthNormalizedColumn (observation)
noncomputable section

def observed (A:ℚ) (J d x:ℕ):ℚ:=
  let s:=J-2*d
  clipped A J d*
    (∑r∈range (min d (J/2)+1),radialFactor A J d r*scaleFactor A J r*
      pruned (A+d) (A-1/2+r) (A+r) s J (J-2*r) (d-r) x)/
    poch (2*(A+d+s)+x) (J-s)

theorem exact (A:ℚ) (J d x:ℕ):observed A J d x=observation A J d x:=by
  unfold observed observation
  dsimp only
  congr 2
  apply sum_congr rfl;intro r hr
  have H:=mem_range.mp hr
  rw [MellinOddKKMarkedDisplacementPruning.exact]
  omega

#print axioms exact
end
end AdS4CFT3.MellinOddKKDisplacementNormalizedColumn
