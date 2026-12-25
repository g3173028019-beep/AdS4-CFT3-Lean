import AdS4CFT3.MellinOddKKDepthNormalizedPivot
/-!
# Exact equality of finite radial trace bands under the depth-normalized pivot

The expensive actual depth-normalized projector has already
been proved. Each surviving lower-radial strip and each group
of consecutive radial shells therefore has the same value as
the prior even-pivot trace. This interface needs neither a new
Ward-source computation nor any old charge-table replay.
-/
namespace AdS4CFT3.MellinOddKKDepthNormalizedBands
open MellinOddKKDepthNormalizedPivot (computed)
open MellinOddKKTriangularReplay (addTerms)
noncomputable section

def strip (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ):ℚ:=
  addTerms (fun j=>g i (l+k+j)*computed p i (l+k+j) (q-i) l) n

theorem strip_same (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ) (hp:1<(p:ℚ)):
    strip g p q l i k n=MellinOddKKClosedTrialRows.strip g p q l i k n:=by
  unfold strip MellinOddKKClosedTrialRows.strip
  apply MellinOddKKHigherRowCertificate.addTerms_congr
  intro j hj
  rw [MellinOddKKDepthNormalizedPivot.exact _ _ _ _ _ hp,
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
end AdS4CFT3.MellinOddKKDepthNormalizedBands
