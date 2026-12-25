import AdS4CFT3.MellinOddKKSixthR3Transport
import AdS4CFT3.MellinOddKKSixthR2PhysicalSource
import AdS4CFT3.MellinOddKKSixthHistoricalAnchors
/-! # Descendant-subtracted sixth shell, q=3, J=6, all regular charges
The two previously archived physical points, the fifth complete
triangle, and the previously solved part of the sixth shell enter by
their named exports. The independent current kernel checks are the
undivided residual, the remaining interpolation nodes and the generic
ancestor insertion. This adapter intentionally does not replay them. -/
namespace AdS4CFT3.MellinOddKKSixthR3PhysicalSource
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSixthTriangle (table)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKPhysicalBlockRecovery (Expansion recovery)

theorem edge {p:ℚ} (hp:1<p) : cell p (table p) 3 3=table p 3 3 :=
  MellinOddKKSixthR3Undivided.source (MellinOddKKSixthHistoricalAnchors.base (by decide))
    (MellinOddKKSixthHistoricalAnchors.held_out (by decide)) hp

theorem actual {p:ℚ} (hp:1<p) : spectrum p 3 3=table p 3 3 :=
  MellinOddKKSixthR3Transport.physical hp (MellinOddKKSixthHistoricalAnchors.base (by decide))
    (MellinOddKKSixthHistoricalAnchors.held_out (by decide)) (fun _ _ h=>MellinOddKKFifthCompleteMatch.complete hp h)
    (fun i j e hi=>MellinOddKKSixthR2PhysicalSource.all_prefix hp (by omega) (by omega))

theorem all_prefix {p:ℚ} (hp:1<p) {i j:ℕ} (d:i+j≤6) (rad:i≤3) : spectrum p i j=table p i j := by
  by_cases old:i+j≤5
  · rw [MellinOddKKSixthTriangle.lower p i j old]
    exact MellinOddKKFifthCompleteMatch.complete hp old
  · by_cases before:i≤2
    · exact MellinOddKKSixthR2PhysicalSource.all_prefix hp d before
    · have I:i=3:=by omega
      have J:j=3:=by omega
      subst i;subst j;exact actual hp

theorem expansion {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g) : g 3 3=(table p 3 3:ℝ) := by
  rw [recovery hp H,actual hp]
#print axioms actual
end AdS4CFT3.MellinOddKKSixthR3PhysicalSource
