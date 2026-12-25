import AdS4CFT3.MellinOddKKCertifiedInitialThreeTowers
import AdS4CFT3.MellinOddKKSingleSumPhysicalTrial
/-!
# All-spin original physical primary recursion with certified closed initial data

The first three physical primary towers are explicit. Every
further radial level uses the original factored closed source
and the single finite signed inverse for each descendant,
including the fully collapsed exact same-spin wave. No finite
candidate charge grid, unknown lower spectrum, Archive premise,
or physical interpolation is required for the executable
recursion itself. Numerical optical-cut matching at any finite
mixed-charge row is a separate exact check.
-/
namespace AdS4CFT3.MellinOddKKSingleSumExecutableTower
open Finset
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKCertifiedInitialThreeTowers (initial)
open MellinOddKKDepthNormalizedTrial (source source_exact)
open MellinOddKKSingleSumPhysicalTrial (computed)
noncomputable section

def evaluate (p q l:ℕ):ℚ:=
  if q≤2 then initial p q l else
  (source p q l-∑i:Fin q,∑k∈range (q-i.val+1),
    evaluate p i.val (l+k)*computed p i.val (l+k) (q-i.val) l)/head₀ p q (2*l)
termination_by q
decreasing_by exact i.isLt

theorem actual (p:ℕ) (hp:1<(p:ℚ)) (q l:ℕ):
    evaluate p q l=spectrum p q l:=by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q ih=>
    rw [evaluate]
    split_ifs with H
    · exact MellinOddKKCertifiedInitialThreeTowers.actual p q l hp H
    · rw [←MellinOddKKFastClosedTower.actual p hp q l]
      rw [MellinOddKKFastClosedTower.evaluate,source_exact p q l hp]
      congr 2
      apply sum_congr rfl;intro i hi
      apply sum_congr rfl;intro k hk
      rw [ih i.val i.isLt (l+k),←MellinOddKKFastClosedTower.actual p hp i.val (l+k),
        MellinOddKKSingleSumPhysicalTrial.exact _ _ _ _ _ hp,MellinOddKKEvenBandPivot.block_exact _ _ _ _ _ hp]

/-- The third inward physical tower has only one direct original-source
equation above the now completely solved q=0,1,2 initial data. -/
theorem third (p l:ℕ) (hp:1<(p:ℚ)):
    MellinOddKKSingleSumPhysicalTrial.trial (initial p) p 3 l=spectrum p 3 l:=by
  rw [MellinOddKKSingleSumPhysicalTrial.trial_same (initial p) p 3 l hp,
      MellinOddKKClosedTrialRows.same (initial p) p 3 l hp,
      MellinOddKKExecutableProjectedRows.original p 3 l hp]
  apply MellinOddKKExecutableProjectedRows.locality
  intro i k hi hk
  exact MellinOddKKCertifiedInitialThreeTowers.actual p i (l+k) hp (by omega)

#print axioms actual
#print axioms third
end
end AdS4CFT3.MellinOddKKSingleSumExecutableTower
