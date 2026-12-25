import AdS4CFT3.MellinOddRRAllOddSeventhActualCompactResidue
import AdS4CFT3.MellinOddRRAllOddAllDepthRelativeOpticalCriterion
import AdS4CFT3.MellinOddRRAllOddSixthShellOptical
/-!
# Exact seventh-shell optical endpoint with all previous cuts available

This is the original physical equality, reduced to a compact,
fully independently defined residual. No closed rational gain
for the two unfinished charges is hidden in the left side.
The first six all-spin cuts remain explicit checked theorems;
the seventh identity itself is not asserted from these inputs.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhActualCompactResidue
open Finset
open MellinOddRRAllOddPrimaryRecurrence (solve)
open MellinOddRRAllOddTreeCut (prediction)
open MellinOddRRAllOddAllDepthNormalizedSolve (coefficient)
open MellinOddKKAllDepthRelativePrimary (headRatio)
open MellinOddRRAllOddAllDepthRelativeTree (relative)
noncomputable section

theorem earlier_optical (i l:ℕ) (I:i<6):solve i l=prediction i l:=by
  interval_cases i
  · exact MellinOddRRAllOddSecondShellOptical.first l
  · exact MellinOddRRAllOddSecondShellOptical.second l
  · exact MellinOddRRAllOddThirdShellOptical.third l
  · exact MellinOddRRAllOddFourthShellOptical.fourth l
  · exact MellinOddRRAllOddFifthShellOptical.fifth l
  · exact MellinOddRRAllOddSixthShellOptical.sixth l

theorem earlier_normalized (i l:ℕ) (I:i<6):
    coefficient i l=headRatio 3 i (2*l)*relative i l:=
  (MellinOddRRAllOddAllDepthRelativeOpticalCriterion.exact_iff i l).1
    (earlier_optical i l I)

theorem seventh_iff (l:ℕ):
    solve 6 l=prediction 6 l ↔residue l=headRatio 3 6 (2*l)*relative 6 l:=by
  rw [MellinOddRRAllOddAllDepthRelativeOpticalCriterion.exact_iff,actual_residue]

theorem physical_seventh_iff (g:ℕ→ℕ→ℚ)
    (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g) (l:ℕ):
    g 6 l=prediction 6 l ↔residue l=headRatio 3 6 (2*l)*relative 6 l:=by
  rw [MellinOddRRAllOddPrimaryRecurrence.inferred g E]
  exact seventh_iff l

end
end AdS4CFT3.MellinOddRRAllOddSeventhActualCompactResidue
