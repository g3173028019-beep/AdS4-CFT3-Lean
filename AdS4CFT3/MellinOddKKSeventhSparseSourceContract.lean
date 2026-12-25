import AdS4CFT3.MellinOddKKSeventhSpinCandidates
import AdS4CFT3.MellinOddKKSparsePhysicalFrontier
/-!
# Three-source test for extending the spin transfer past its fitted band

One finite external charge can certify the successive new spins 14,
12 and 10 at radial orders zero, one and two. All six-shell spectral
ancestors remain explicit inputs; verifying the raw q=2 residual alone
would not suffice. The contract makes no all-charge inference.
-/
namespace AdS4CFT3.MellinOddKKSeventhSparseSourceContract
open MellinOddKKSixthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSeventhSpinCandidates (candidate inherited sourceTest source_eq)

theorem frontier {p:ℕ} (below:∀i j,i+j≤6→spectrum p i j=table p i j)
    (leading:sourceTest p 0 7) (first:sourceTest p 1 6) (second:sourceTest p 2 5)
    {q l:ℕ} (degree:q+l≤7) (radial:q≤2) : spectrum p q l=candidate p q l := by
  apply MellinOddKKSparsePhysicalFrontier.extend (D:=6) (R:=2) _ _ q l degree radial
  · intro i j small;rw [inherited _ small];exact below i j small
  · intro i j h hi
    interval_cases i
    · have J:j=7:=by omega
      subst j;exact source_eq leading
    · have J:j=6:=by omega
      subst j;exact source_eq first
    · have J:j=5:=by omega
      subst j;exact source_eq second

theorem first_only {p:ℕ} (below:∀i j,i+j≤6→spectrum p i j=table p i j)
    (leading:sourceTest p 0 7) (first:sourceTest p 1 6) : spectrum p 1 6=candidate p 1 6 := by
  apply MellinOddKKSparsePhysicalFrontier.extend (D:=6) (R:=1) _ _ 1 6 (by decide) (by decide)
  · intro i j small;rw [inherited _ small];exact below i j small
  · intro i j h hi
    interval_cases i
    · have J:j=7:=by omega
      subst j;exact source_eq leading
    · have J:j=6:=by omega
      subst j;exact source_eq first
#print axioms frontier
end AdS4CFT3.MellinOddKKSeventhSparseSourceContract
