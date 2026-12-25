import AdS4CFT3.MellinOddKKNineteenWardMeasuredRows
import AdS4CFT3.MellinOddKKNineteenLiteralBridge

/-!
# Complete finite subtractions at charge 3 and 5 entering τ=19

The two new scalars are obtained from their respective tree-level
four-leg Ward sources, before comparison with any loop coefficient.
The old triangles are exactly the separately archived CP48 endpoints.
-/
namespace AdS4CFT3.MellinOddKKWardNineteenPhysicalShells
open MellinOddKKWardNineteenTables
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherRowCertificate (trial)

theorem source5 (q : Fin 8) :
    trial grid5 5 q.val (7-q.val)=edge5 q.val := by
  apply MellinOddKKNineteenLiteralBridge.trial5 q
  exact MellinOddKKNineteenWardMeasuredRows.source5 q

theorem shell5 (old : ∀ i j, i+j≤6 → spectrum 5 i j=below5 i j)
    (q l : ℕ) (h : q+l≤7) : spectrum 5 q l=grid5 q l :=
  recover (d:=6) old source5 q l h

theorem scalar5 (old : ∀ i j, i+j≤6 → spectrum 5 i j=below5 i j) :
    spectrum 5 7 0=26731715696/79062555 := by
  rw [shell5 old 7 0 (by decide)] <;> rfl

theorem source3 (q : Fin 9) :
    trial grid3 3 q.val (8-q.val)=edge3 q.val := by
  apply MellinOddKKNineteenLiteralBridge.trial3 q
  exact MellinOddKKNineteenWardMeasuredRows.source3 q

theorem shell3 (old : ∀ i j, i+j≤7 → spectrum 3 i j=below3 i j)
    (q l : ℕ) (h : q+l≤8) : spectrum 3 q l=grid3 q l :=
  recover (d:=7) old source3 q l h

theorem scalar3 (old : ∀ i j, i+j≤7 → spectrum 3 i j=below3 i j) :
    spectrum 3 8 0=5990745027050/129298902447 := by
  rw [shell3 old 8 0 (by decide)] <;> rfl
/-- Comparison made *after* both tree extractions: the independently inverted
ninth loop pole tests precisely this residual. -/
theorem measured_residual
    (old3 : ∀ i j, i+j≤7 → spectrum 3 i j=below3 i j)
    (old5 : ∀ i j, i+j≤6 → spectrum 5 i j=below5 i j) :
    spectrum 3 8 0+(350/221)*spectrum 5 7 0=75225888679690/129298902447 := by
  rw [scalar3 old3, scalar5 old5]
  norm_num
#print axioms measured_residual
end AdS4CFT3.MellinOddKKWardNineteenPhysicalShells
