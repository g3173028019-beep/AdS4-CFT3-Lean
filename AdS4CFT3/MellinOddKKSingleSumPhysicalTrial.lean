import AdS4CFT3.MellinOddKKSingleSumDescendantProjection
import AdS4CFT3.MellinOddKKClosedSelectorBands
/-!
# Exact one-sum physical Ward trial with certified closed endpoints

Retain the fully collapsed diagonal and earlier two radial
wave identities. Every other transfer is evaluated directly
by the genuine normalized collinear inverse, in a single
finite sum. This avoids recursive evaluation of already
eliminated lower pivots while preserving the original source
and all previously checked ancestor evidence.
-/
namespace AdS4CFT3.MellinOddKKSingleSumPhysicalTrial
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKDepthNormalizedTrial (source source_exact)
open MellinOddKKSingleSumDescendantProjection (readout)
noncomputable section

def computed (p i j d l:ℕ):ℚ:=
  if j=l ∨ d≤2 then MellinOddKKClosedTransferSelector.computed p i j d l
  else head₀ p i (2*j)*readout (a₀ p+i) (2*j) d (2*l)

theorem exact (p i j d l:ℕ) (hp:1<(p:ℚ)):
    computed p i j d l=transfer p i (2*j) d (2*l):=by
  unfold computed
  split_ifs
  · exact MellinOddKKClosedTransferSelector.exact p i j d l hp
  · exact (MellinOddKKSingleSumDescendantProjection.actual p i j d (2*l) hp).symm

def strip (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ):ℚ:=
  addTerms (fun j=>g i (l+k+j)*computed p i (l+k+j) (q-i) l) n

theorem strip_same (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ) (hp:1<(p:ℚ)):
    strip g p q l i k n=MellinOddKKClosedTrialRows.strip g p q l i k n:=by
  unfold strip MellinOddKKClosedTrialRows.strip
  apply MellinOddKKHigherRowCertificate.addTerms_congr
  intro j hj
  rw [exact _ _ _ _ _ hp,MellinOddKKEvenBandPivot.block_exact _ _ _ _ _ hp]

def band (g:ℕ→ℕ→ℚ) (p q l start n:ℕ):ℚ:=
  addTerms (fun k=>strip g p q l (start+k) 0 (q-(start+k)+1)) n

theorem band_same (g:ℕ→ℕ→ℚ) (p q l start n:ℕ) (hp:1<(p:ℚ)):
    band g p q l start n=MellinOddKKClosedRadialBands.band g p q l start n:=by
  unfold band MellinOddKKClosedRadialBands.band
  apply MellinOddKKHigherRowCertificate.addTerms_congr
  intro k hk
  exact strip_same g p q l (start+k) 0 (q-(start+k)+1) hp

def trial (g:ℕ→ℕ→ℚ) (p q l:ℕ):ℚ:=(source p q l-band g p q l 0 q)/head₀ p q (2*l)

theorem trial_same (g:ℕ→ℕ→ℚ) (p q l:ℕ) (hp:1<(p:ℚ)):
    trial g p q l=MellinOddKKClosedTrialRows.trial g p q l:=by
  unfold trial
  rw [source_exact p q l hp,band_same g p q l 0 q hp,
      MellinOddKKClosedRadialBands.trial_band]

#print axioms trial_same
end
end AdS4CFT3.MellinOddKKSingleSumPhysicalTrial
