import AdS4CFT3.MellinOddKKSixthR3Undivided
import AdS4CFT3.MellinOddKKSixthAncestorInsertion
/-! # Verified ancestry glue for the sixth-shell q=3, J=6 radial source
All of the new interpolation and the physical spin/radial substitution
are checked here. Previous spectra and two old point receipts remain
precisely typed premises, not new equality assumptions lumped into an
unspecified candidate. Historical exports are attached separately. -/
namespace AdS4CFT3.MellinOddKKSixthR3Transport
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKCertifiedRowPrefix (meshPoint)
open MellinOddKKSixthTriangle (table)
theorem physical {p:ℚ} (hp:1<p)
    (base:meshPoint table 3 3 1) (far:meshPoint table 3 3 45)
    (older:∀i j,i+j≤5→spectrum p i j=MellinOddKKFifthTriangle.table p i j)
    (before:∀i j,i+j=6→i<3→spectrum p i j=table p i j) : spectrum p 3 3=table p 3 3 :=
  MellinOddKKSixthAncestorInsertion.transfer (q:=3) (l:=3) (by decide) older before
    (MellinOddKKSixthR3Undivided.source base far hp)

theorem completed_prefix {p:ℚ} (hp:1<p)
    (base:meshPoint table 3 3 1) (far:meshPoint table 3 3 45)
    (older:∀i j,i+j≤5→spectrum p i j=MellinOddKKFifthTriangle.table p i j)
    (before:∀i j,i+j=6→i<3→spectrum p i j=table p i j)
    {i j:ℕ} (inside:i+j≤6) (rad:i≤3) : spectrum p i j=table p i j := by
  by_cases small:i+j≤5
  · rw [MellinOddKKSixthTriangle.lower p i j small];exact older i j small
  · by_cases earlier:i<3
    · exact before i j (by omega) earlier
    · have I:i=3:=by omega
      have J:j=3:=by omega
      subst i;subst j;exact physical hp base far older before
#print axioms physical
end AdS4CFT3.MellinOddKKSixthR3Transport
