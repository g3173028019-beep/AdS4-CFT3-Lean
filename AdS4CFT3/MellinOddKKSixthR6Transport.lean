import AdS4CFT3.MellinOddKKSixthR6Undivided
import AdS4CFT3.MellinOddKKSixthAncestorInsertion
/-! # Verified ancestry glue for the sixth-shell q=6, J=0 radial source
All of the new interpolation and the physical spin/radial substitution
are checked here. Previous spectra and two old point receipts remain
precisely typed premises, not new equality assumptions lumped into an
unspecified candidate. Historical exports are attached separately. -/
namespace AdS4CFT3.MellinOddKKSixthR6Transport
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKCertifiedRowPrefix (meshPoint)
open MellinOddKKSixthTriangle (table)
theorem physical {p:ℚ} (hp:1<p)
    (base:meshPoint table 6 0 1) (far:meshPoint table 6 0 45)
    (older:∀i j,i+j≤5→spectrum p i j=MellinOddKKFifthTriangle.table p i j)
    (before:∀i j,i+j=6→i<6→spectrum p i j=table p i j) : spectrum p 6 0=table p 6 0 :=
  MellinOddKKSixthAncestorInsertion.transfer (q:=6) (l:=0) (by decide) older before
    (MellinOddKKSixthR6Undivided.source base far hp)

theorem completed_prefix {p:ℚ} (hp:1<p)
    (base:meshPoint table 6 0 1) (far:meshPoint table 6 0 45)
    (older:∀i j,i+j≤5→spectrum p i j=MellinOddKKFifthTriangle.table p i j)
    (before:∀i j,i+j=6→i<6→spectrum p i j=table p i j)
    {i j:ℕ} (inside:i+j≤6) (rad:i≤6) : spectrum p i j=table p i j := by
  by_cases small:i+j≤5
  · rw [MellinOddKKSixthTriangle.lower p i j small];exact older i j small
  · by_cases earlier:i<6
    · exact before i j (by omega) earlier
    · have I:i=6:=by omega
      have J:j=0:=by omega
      subst i;subst j;exact physical hp base far older before
#print axioms physical
end AdS4CFT3.MellinOddKKSixthR6Transport
