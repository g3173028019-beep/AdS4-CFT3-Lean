import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-!
# Exact original normalized spin-strip partition into radial shells

At high radial depth a single ancestor spin can still have many
retained original angular shells. Expose their actual disjoint sum
without changing the relative physical transfer or the normalized
trial arithmetic. This decomposition is useful for bounded kernel
certificates when even a single spin strip is too expensive.
-/
namespace AdS4CFT3.MellinOddKKNormalizedSingleSpinShell
open Finset
open MellinOddKKChargeReadout (a₀)
open MellinOddKKNormalizedTrialRows (strip)
open MellinOddKKRelativeSpinSource (spin)
open MellinOddKKRelativePhysicalTransfer (relative)
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

/-- The actual single ancestor chooses the original high-depth
pruned-shell branch. Every retained shell r≤k enters, and no
discarded shell can support the target spin 2l. -/
theorem original (g:ℕ→ℕ→ℚ) (p q l i k:ℕ)
    (D:2<q-i) (K:0<k) (bound:k≤q-i):
    strip g p q l i k 1 =
      (spin (a₀ p) (2*l) k*g i (l+k)*
        clipped (a₀ p+i) (2*(l+k)) (q-i))*
      ∑r∈range (k+1),
        radialFactor (a₀ p+i) (2*(l+k)) (q-i) r*
        scaleFactor (a₀ p+i) (2*(l+k)) r*
        readout (a₀ p+i+r) (2*(l+k)-2*r) (q-i-r) (2*l):=by
  unfold strip
  simp only [MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  unfold relative
  simp only [if_neg (show l+k≠l by omega),
    if_neg (show ¬(q-i=1 ∧ l+k=l+1) by omega),
    if_neg (show ¬(q-i=2 ∧ l+k=l+1) by omega),
    if_neg (show ¬(q-i=2 ∧ l+k=l+2) by omega),
    if_pos (show l+k-(q-i)≤l ∧ l≤l+k by omega)]
  unfold direct
  rw [show (2*(l+k)-2*l)/2=k by omega,min_eq_right bound]
  ring

#print axioms original
end
end AdS4CFT3.MellinOddKKNormalizedSingleSpinShell
