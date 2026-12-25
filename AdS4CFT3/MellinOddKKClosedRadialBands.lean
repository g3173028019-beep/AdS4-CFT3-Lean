import AdS4CFT3.MellinOddKKClosedTrialRows
/-!
# Splitting closed radial ancestry without repeated old source nodes

For deep new rows, groups of consecutive lower radial shells can
be certified once and joined in the original finite sum. Each
band contains exactly the actual even-pivot contribution; this
preserves the complete original source and every relevant spin.
-/
namespace AdS4CFT3.MellinOddKKClosedRadialBands
open MellinOddKKClosedTrialRows (strip trial)
open MellinOddKKFastClosedTower (source)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKIndividualTraceStrips (partition)
open MellinOddKKChargeReadout (head₀)
noncomputable section

def band (g:ℕ→ℕ→ℚ) (p q l start n:ℕ):ℚ:=
  addTerms (fun k=>strip g p q l (start+k) 0 (q-(start+k)+1)) n

theorem append (g:ℕ→ℕ→ℚ) (p q l start a b:ℕ):
    band g p q l start (a+b)=band g p q l start a+band g p q l (start+a) b:=by
  simpa only [band,Nat.add_assoc] using partition
    (fun k=>strip g p q l (start+k) 0 (q-(start+k)+1)) a b

theorem trial_band (g:ℕ→ℕ→ℚ) (p q l:ℕ):
    trial g p q l=(source p q l-band g p q l 0 q)/head₀ p q (2*l):=by
  unfold trial band
  simp

#print axioms append
end
end AdS4CFT3.MellinOddKKClosedRadialBands
