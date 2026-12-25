import AdS4CFT3.MellinOddKKSixthR5Undivided
import AdS4CFT3.MellinOddKKSixthAncestorInsertion
/-! # Verified ancestry glue for the sixth-shell q=5, J=2 radial source
All of the new interpolation and the physical spin/radial substitution
are checked here. Previous spectra and two old point receipts remain
precisely typed premises, not new equality assumptions lumped into an
unspecified candidate. Historical exports are attached separately. -/
namespace AdS4CFT3.MellinOddKKSixthR5Transport
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKCertifiedRowPrefix (meshPoint)
open MellinOddKKSixthTriangle (table)
theorem physical {p:ℚ} (hp:1<p)
    (base:meshPoint table 5 1 1) (far:meshPoint table 5 1 45)
    (older:∀i j,i+j≤5→spectrum p i j=MellinOddKKFifthTriangle.table p i j)
    (before:∀i j,i+j=6→i<5→spectrum p i j=table p i j) : spectrum p 5 1=table p 5 1 :=
  MellinOddKKSixthAncestorInsertion.transfer (q:=5) (l:=1) (by decide) older before
    (MellinOddKKSixthR5Undivided.source base far hp)

theorem completed_prefix {p:ℚ} (hp:1<p)
    (base:meshPoint table 5 1 1) (far:meshPoint table 5 1 45)
    (older:∀i j,i+j≤5→spectrum p i j=MellinOddKKFifthTriangle.table p i j)
    (before:∀i j,i+j=6→i<5→spectrum p i j=table p i j)
    {i j:ℕ} (inside:i+j≤6) (rad:i≤5) : spectrum p i j=table p i j := by
  by_cases small:i+j≤5
  · rw [MellinOddKKSixthTriangle.lower p i j small];exact older i j small
  · by_cases earlier:i<5
    · exact before i j (by omega) earlier
    · have I:i=5:=by omega
      have J:j=1:=by omega
      subst i;subst j;exact physical hp base far older before
#print axioms physical
end AdS4CFT3.MellinOddKKSixthR5Transport
