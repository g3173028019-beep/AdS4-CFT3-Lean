import AdS4CFT3.MellinOddKKNormalizedCandidateBridge
/-!
# Exact original absolute-to-normalized strip and band attachment

The previous normalized-trial theorem compares complete residuals.
Here each disjoint ancestor strip and radial band retains the same
physical normalization. This transports newly measured dimensionless
pieces to their original absolute trace statements without evaluating
a long-spin Ward head for every ancestor. Finite candidate conversion
is an explicit locality premise, not assumed physicality of the grid.
-/
namespace AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
open Finset
open MellinOddKKChargeReadout (a₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate ancestor)
open MellinOddKKRayTriangle (addTerms_range)
open MellinOddKKRelativeSpinSource (weight_pos)
noncomputable section

theorem strip_scaled (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ) (hp:1<(p:ℚ)):
    MellinOddKKClosedTrialRows.strip g p q l i k n/
      weight (a₀ p) (2*l)=
      MellinOddKKNormalizedTrialRows.strip (normalizeCandidate g p) p q l i k n:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.strip_same g p q l i k n hp]
  unfold MellinOddKKPrunedShellPhysicalTrial.strip MellinOddKKNormalizedTrialRows.strip
  simp only [addTerms_range,Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  simpa only [Nat.add_assoc] using ancestor g p q l i (k+j) hp

theorem band_scaled (g:ℕ→ℕ→ℚ) (p q l start n:ℕ) (hp:1<(p:ℚ)):
    MellinOddKKClosedRadialBands.band g p q l start n/
      weight (a₀ p) (2*l)=
      MellinOddKKNormalizedTrialRows.band (normalizeCandidate g p) p q l start n:=by
  unfold MellinOddKKClosedRadialBands.band MellinOddKKNormalizedTrialRows.band
  simp only [addTerms_range,Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  exact strip_scaled g p q l (start+j) 0 (q-(start+j)+1) hp

theorem strip_locality (u v:ℕ→ℕ→ℚ) (p q l i k n:ℕ)
    (H:∀j,j<n→u i (l+k+j)=v i (l+k+j)):
    MellinOddKKNormalizedTrialRows.strip u p q l i k n=
      MellinOddKKNormalizedTrialRows.strip v p q l i k n:=by
  unfold MellinOddKKNormalizedTrialRows.strip
  apply MellinOddKKHigherRowCertificate.addTerms_congr
  intro j hj
  rw [H j hj]

theorem band_locality (u v:ℕ→ℕ→ℚ) (p q l start n:ℕ)
    (H:∀i j,i<n→j<q-(start+i)+1→
       u (start+i) (l+j)=v (start+i) (l+j)):
    MellinOddKKNormalizedTrialRows.band u p q l start n=
      MellinOddKKNormalizedTrialRows.band v p q l start n:=by
  unfold MellinOddKKNormalizedTrialRows.band
  apply MellinOddKKHigherRowCertificate.addTerms_congr
  intro i hi
  apply strip_locality
  intro j hj
  simpa only [Nat.add_zero] using H i j hi hj

/-- Transport a disjoint normalized spin strip to the original
absolute trace using only the precise candidate entries it reads. -/
theorem absolute_strip (g u:ℕ→ℕ→ℚ) (p q l i k n:ℕ)
    (hp:1<(p:ℚ))
    (C:∀j,j<n→normalizeCandidate g p i (l+k+j)=u i (l+k+j))
    {v:ℚ} (H:MellinOddKKNormalizedTrialRows.strip u p q l i k n=
      v/weight (a₀ p) (2*l)):
    MellinOddKKClosedTrialRows.strip g p q l i k n=v:=by
  have W:weight (a₀ p) (2*l)≠0:=(weight_pos (by unfold a₀;linarith) _).ne'
  rw [←strip_locality (normalizeCandidate g p) u p q l i k n C,
    ←strip_scaled g p q l i k n hp] at H
  exact (div_left_inj' W).mp H

/-- Attach exactly one independently measured normalized original
band. The saved conversion is limited to its actual finite entries. -/
theorem absolute_band (g u:ℕ→ℕ→ℚ) (p q l start n:ℕ)
    (hp:1<(p:ℚ))
    (C:∀i j,i<n→j<q-(start+i)+1→
      normalizeCandidate g p (start+i) (l+j)=u (start+i) (l+j))
    {v:ℚ} (H:MellinOddKKNormalizedTrialRows.band u p q l start n=
      v/weight (a₀ p) (2*l)):
    MellinOddKKClosedRadialBands.band g p q l start n=v:=by
  have W:weight (a₀ p) (2*l)≠0:=(weight_pos (by unfold a₀;linarith) _).ne'
  rw [←band_locality (normalizeCandidate g p) u p q l start n C,
    ←band_scaled g p q l start n hp] at H
  exact (div_left_inj' W).mp H

#print axioms strip_scaled
#print axioms band_scaled
#print axioms absolute_strip
#print axioms absolute_band
end
end AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
