import AdS4CFT3.MellinOddKKSixthR2Transport
import AdS4CFT3.MellinOddKKSixthFiniteSource
/-!
# Joined actual sixth-shell prefix to q=2, J=8

Every newly closed cell uses its previously closed actual ancestors
within this one checked chain. The only inputs left at the boundary
are the CP45 fifth triangle and its existing two high-spin sixth cells
and physical point receipts. No intermediate q≥2 solution is assumed.
-/
namespace AdS4CFT3.MellinOddKKSixthJoinedPrefix2
open MellinOddKKSixthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSixthFiniteSource (Archive Expansion)
theorem rows {p:ℚ} (hp:1<p) (H:Archive p) {i j:ℕ} (d:i+j≤6) (r:i≤2):
    spectrum p i j=table p i j :=by
  apply MellinOddKKSixthR2Transport.completed_prefix hp (H.three 2 4 (by decide)) (H.fortySeven 2 4 (by decide)) H.lower _ d r
  intro a b e h
  exact H.high a b e (by omega)
theorem expanded {p:ℚ} (hp:1<p) (H:Archive p) {g:ℕ→ℕ→ℝ} (fixed:Expansion 2 p g)
    {i j:ℕ} (d:i+j≤6) (r:i≤2):g i j=(table p i j:ℝ) := by
  rw [MellinOddKKSixthFiniteSource.recover hp fixed i j d r,rows hp H d r]
theorem absolute {p:ℚ} (hp:1<p) (H:Archive p) {A:ℝ} (nz:A≠0) {g:ℕ→ℕ→ℝ}
    (fixed:Expansion 2 p (fun i j=>g i j/A)) {i j:ℕ} (d:i+j≤6) (r:i≤2):g i j=A*(table p i j:ℝ) :=
  MellinOddKKSixthFiniteSource.signed hp nz fixed d r (rows hp H d r)
#print axioms rows
#print axioms expanded
end AdS4CFT3.MellinOddKKSixthJoinedPrefix2
