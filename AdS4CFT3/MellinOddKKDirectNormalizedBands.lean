import AdS4CFT3.MellinOddKKDirectNormalizedTransfer
import AdS4CFT3.MellinOddKKDepthNormalizedBands
/-!
# Exact finite radial bands with the original isolated-root evaluator

Every transfer within a band is separately equal to its
previous original-source evaluator. Retain actual lower radial
spectra and the same triangular solve; delete no physical term.
-/
namespace AdS4CFT3.MellinOddKKDirectNormalizedBands
open MellinOddKKDirectNormalizedTransfer (computed)
open MellinOddKKTriangularReplay (addTerms)
noncomputable section

def strip (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ):ℚ:=
  addTerms (fun j=>g i (l+k+j)*computed p i (l+k+j) (q-i) l) n

theorem strip_same (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ) (hp:1<(p:ℚ)):
    strip g p q l i k n=MellinOddKKClosedTrialRows.strip g p q l i k n:=by
  unfold strip MellinOddKKClosedTrialRows.strip
  apply MellinOddKKHigherRowCertificate.addTerms_congr
  intro j hj
  rw [MellinOddKKDirectNormalizedTransfer.exact _ _ _ _ _ hp,
      MellinOddKKEvenBandPivot.block_exact _ _ _ _ _ hp]

def band (g:ℕ→ℕ→ℚ) (p q l start n:ℕ):ℚ:=
  addTerms (fun k=>strip g p q l (start+k) 0 (q-(start+k)+1)) n

theorem band_same (g:ℕ→ℕ→ℚ) (p q l start n:ℕ) (hp:1<(p:ℚ)):
    band g p q l start n=MellinOddKKClosedRadialBands.band g p q l start n:=by
  unfold band MellinOddKKClosedRadialBands.band
  apply MellinOddKKHigherRowCertificate.addTerms_congr
  intro k hk
  exact strip_same g p q l (start+k) 0 (q-(start+k)+1) hp

#print axioms band_same
end
end AdS4CFT3.MellinOddKKDirectNormalizedBands
