import AdS4CFT3.MellinOddKKDepthNormalizedBands
import AdS4CFT3.MellinOddKKSpinFactoredSource
/-!
# Use the exact depth-normalized source and even pivot in a new Ward row

Both ingredients are equal to their existing physical evaluators.
The bare incoming source has a common spin-length weight computed
once, multiplied by q-length pole factors. Descendant evaluation
has absolute head outside the depth-normalized pivot. Original
radial trace bands and full trial equality remain unchanged, so
existing certified ancestor nodes can be reused without replay.
-/
namespace AdS4CFT3.MellinOddKKDepthNormalizedTrial
open MellinOddKKChargeReadout (a₀ B₀ head₀ residue₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKSpinFactoredSource (ratio reduced)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKRayTriangle (addTerms_range)
open MellinOddKKDepthNormalizedBands (band band_same)
noncomputable section

def source (p q l:ℕ):ℚ:=
  weight (a₀ (p:ℚ)+q) (2*l)*
    addTerms (fun k=>residue₀ p q k*ratio (B₀ (p:ℚ)+q) (q-k) (2*l)) (q+1)

theorem source_exact (p q l:ℕ) (hp:1<(p:ℚ)):
    source p q l=MellinOddKKFastClosedTower.source p q l:=by
  calc
    _=weight (a₀ (p:ℚ)+q) (2*l)*reduced p q l:=by
      unfold source reduced
      congr 1
      exact addTerms_range _ _
    _=MellinOddKKClosedProjectedRecurrence.exactSource p q l:=
      (MellinOddKKSpinFactoredSource.physical hp q l).symm
    _=_:=(MellinOddKKFastClosedTower.source_exact p q l).symm

def trial (g:ℕ→ℕ→ℚ) (p q l:ℕ):ℚ:=
  (source p q l-band g p q l 0 q)/head₀ p q (2*l)

theorem trial_same (g:ℕ→ℕ→ℚ) (p q l:ℕ) (hp:1<(p:ℚ)):
    trial g p q l=MellinOddKKClosedTrialRows.trial g p q l:=by
  unfold trial
  rw [source_exact p q l hp,band_same g p q l 0 q hp,
    MellinOddKKClosedRadialBands.trial_band]

#print axioms trial_same
end
end AdS4CFT3.MellinOddKKDepthNormalizedTrial
