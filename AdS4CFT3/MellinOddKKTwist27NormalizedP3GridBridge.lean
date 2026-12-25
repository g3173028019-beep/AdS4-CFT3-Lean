import AdS4CFT3.MellinOddKKTwist27NormalizedP3GridConversion0
import AdS4CFT3.MellinOddKKTwist27NormalizedP3GridConversion4
import AdS4CFT3.MellinOddKKTwist27NormalizedP3GridConversion8
/-!
# Use the exact converted grid in the previous absolute Ward certificate
The literal normalized table is algebraically tied to the original
candidate table only on its genuine finite support. Any successful
new normalized residual then implies the unchanged previous
absolute original trial equality.
-/
namespace AdS4CFT3.MellinOddKKTwist27NormalizedP3GridBridge
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKTwist27SourceGrid (next3)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
open MellinOddKKNormalizedTrialRows (trial locality)

theorem conversion (q l:ℕ) (h:q+l≤12):
    normalizeCandidate next3 3 q l=grid q l:=by
  have H:q≤12:=by omega
  interval_cases q
  · exact MellinOddKKTwist27NormalizedP3GridConversion0.row0 ⟨l,by omega⟩
  · exact MellinOddKKTwist27NormalizedP3GridConversion0.row1 ⟨l,by omega⟩
  · exact MellinOddKKTwist27NormalizedP3GridConversion0.row2 ⟨l,by omega⟩
  · exact MellinOddKKTwist27NormalizedP3GridConversion0.row3 ⟨l,by omega⟩
  · exact MellinOddKKTwist27NormalizedP3GridConversion4.row4 ⟨l,by omega⟩
  · exact MellinOddKKTwist27NormalizedP3GridConversion4.row5 ⟨l,by omega⟩
  · exact MellinOddKKTwist27NormalizedP3GridConversion4.row6 ⟨l,by omega⟩
  · exact MellinOddKKTwist27NormalizedP3GridConversion4.row7 ⟨l,by omega⟩
  · exact MellinOddKKTwist27NormalizedP3GridConversion8.row8 ⟨l,by omega⟩
  · exact MellinOddKKTwist27NormalizedP3GridConversion8.row9 ⟨l,by omega⟩
  · exact MellinOddKKTwist27NormalizedP3GridConversion8.row10 ⟨l,by omega⟩
  · exact MellinOddKKTwist27NormalizedP3GridConversion8.row11 ⟨l,by omega⟩
  · exact MellinOddKKTwist27NormalizedP3GridConversion8.row12 ⟨l,by omega⟩

theorem absolute (q l:ℕ) (h:q+l≤12)
    (H:trial grid 3 q l=grid q l):
    MellinOddKKClosedTrialRows.trial next3 3 q l=next3 q l:=by
  apply MellinOddKKNormalizedCandidateBridge.absolute next3 3 q l (by norm_num)
  rw [locality 3 q l (normalizeCandidate next3 3) grid,H,conversion q l h]
  intro i k hi hk
  apply conversion
  omega

#print axioms absolute
end AdS4CFT3.MellinOddKKTwist27NormalizedP3GridBridge
