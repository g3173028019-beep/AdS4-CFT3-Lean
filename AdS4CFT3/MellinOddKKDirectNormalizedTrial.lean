import AdS4CFT3.MellinOddKKDirectNormalizedBands
import AdS4CFT3.MellinOddKKDepthNormalizedTrial
/-!
# Exact new Ward trial with the scalar highest-wave and pruned pivot
Both source and descendants equal their original Ward expressions.
This gives the unchanged exact lower triangular recursion.
-/
namespace AdS4CFT3.MellinOddKKDirectNormalizedTrial
open MellinOddKKChargeReadout (head₀)
open MellinOddKKDepthNormalizedTrial (source source_exact)
open MellinOddKKDirectNormalizedBands (band band_same)
noncomputable section

def trial (g:ℕ→ℕ→ℚ) (p q l:ℕ):ℚ:=(source p q l-band g p q l 0 q)/head₀ p q (2*l)

theorem trial_same (g:ℕ→ℕ→ℚ) (p q l:ℕ) (hp:1<(p:ℚ)):
    trial g p q l=MellinOddKKClosedTrialRows.trial g p q l:=by
  unfold trial
  rw [source_exact p q l hp,band_same g p q l 0 q hp,
      MellinOddKKClosedRadialBands.trial_band]

#print axioms trial_same
end
end AdS4CFT3.MellinOddKKDirectNormalizedTrial
