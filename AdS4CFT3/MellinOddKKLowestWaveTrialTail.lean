import AdS4CFT3.MellinOddKKLowestWaveTrialEndpoint
/-!
# Exact closed-tail separation in the original all-depth Ward trial

Keep the full physical source and every other ancestor offset
unchanged. The last offset of each radial shell is now an explicit
short all-depth lowest-wave factor. Separate that term by the
existing exact strip partition, and sum over the same original
radial interval. This gives a dependency-preserving equivalent
certificate for subsequent high-twist rows, not a new physical
ansatz or a change of the original trial definition.
-/
namespace AdS4CFT3.MellinOddKKLowestWaveTrialTail
open Finset
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKRayTriangle (addTerms_range)
open MellinOddKKChargeReadout (a₀)
open MellinOddKKRelativeSpinSource (spin)
open MellinOddKKLowestWaveClosedAllDepth (lowest)
open MellinOddKKNormalizedTrialRows (strip band source trial)
open MellinOddKKNormalizedPhysicalRecurrence (normalized)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
noncomputable section

/-- Exact all-depth physical lowest-wave contribution from the
largest allowed ancestor spin in the original radial shell i. -/
def last (g:ℕ→ℕ→ℚ) (p q l i:ℕ):ℚ:=
    spin (a₀ p) (2*l) (q-i)*g i (l+(q-i))*lowest (2*(l+(q-i))) (q-i)

def prefixBand (g:ℕ→ℕ→ℚ) (p q l start n:ℕ):ℚ:=
    addTerms (fun i=>strip g p q l (start+i) 0 (q-(start+i))) n

def closedTail (g:ℕ→ℕ→ℚ) (p q l start n:ℕ):ℚ:=
    addTerms (fun i=>last g p q l (start+i)) n

theorem strip_split (g:ℕ→ℕ→ℚ) (p q l i:ℕ) (hp:1<(p:ℚ)):
    strip g p q l i 0 (q-i+1)=strip g p q l i 0 (q-i)+last g p q l i:=by
  rw [MellinOddKKNormalizedTrialRows.strip_append g p q l i 0 (q-i) 1]
  simp only [Nat.zero_add,MellinOddKKLowestWaveTrialEndpoint.last_strip g p q l i hp,last]

theorem band_split (g:ℕ→ℕ→ℚ) (p q l start n:ℕ) (hp:1<(p:ℚ)):
    band g p q l start n=prefixBand g p q l start n+closedTail g p q l start n:=by
  unfold band prefixBand closedTail
  simp only [addTerms_range]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  exact strip_split g p q l (start+i) hp

/-- Reduced certificate expression, identical to the original
normalized trial, with only the exact last offset factored out. -/
def tailTrial (g:ℕ→ℕ→ℚ) (p q l:ℕ):ℚ:=
    source p q l-(prefixBand g p q l 0 q+closedTail g p q l 0 q)

theorem same (g:ℕ→ℕ→ℚ) (p q l:ℕ) (hp:1<(p:ℚ)):
    trial g p q l=tailTrial g p q l:=by
  unfold trial tailTrial
  rw [band_split g p q l 0 q hp]

theorem physical (p q l:ℕ) (hp:1<(p:ℚ)):
    tailTrial (normalized p) p q l=normalized p q l:=by
  rw [←same (normalized p) p q l hp,MellinOddKKNormalizedTrialRows.actual p q l hp]

/-- A future certificate using the smaller exact expression
discharges the very same absolute primary equation. No assumption
that the finite candidate grid is already physical is introduced. -/
theorem absolute_certificate (g:ℕ→ℕ→ℚ) (p q l:ℕ) (hp:1<(p:ℚ))
    (H:tailTrial (normalizeCandidate g p) p q l=normalizeCandidate g p q l):
    MellinOddKKClosedTrialRows.trial g p q l=g q l:=by
  apply MellinOddKKNormalizedCandidateBridge.absolute g p q l hp
  rwa [same (normalizeCandidate g p) p q l hp]

#print axioms band_split
#print axioms physical
#print axioms absolute_certificate
end
end AdS4CFT3.MellinOddKKLowestWaveTrialTail
