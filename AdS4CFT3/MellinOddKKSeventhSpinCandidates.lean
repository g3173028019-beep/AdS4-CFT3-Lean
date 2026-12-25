import AdS4CFT3.MellinOddKKSecondSpinTransfer
import AdS4CFT3.MellinOddKKFirstRadialSpinTransfer
import AdS4CFT3.MellinOddKKPackedSixthReplay
/-!
# Out-of-band seventh shell: a sparse three-cell spin-transfer forecast

The leading contour spin recursion, the first radial ratio inferred
through J=10 and the new second radial ratio through J=8 suggest three
next entries. They are used solely as *candidates*. The original local
Ward equations can validate or falsify them at an external charge,
without allowing any of the as-yet-unmeasured low-spin seventh cells
to enter the trial.
-/
namespace AdS4CFT3.MellinOddKKSeventhSpinCandidates
open MellinOddKKSixthTriangle (table)
open MellinOddKKHigherRowCertificate (trial)
def lead (p:ℚ):ℕ→ℚ
  | 0=>1
  | J+1=>lead p J*((2*(J:ℚ)+2)/(2*(J:ℚ)+1))*((p+2*(J:ℚ))/(p+2*(J:ℚ)+1))
def candidate (p:ℚ):ℕ→ℕ→ℚ
  | 0,7=>lead p 14
  | 1,6=>MellinOddKKFirstRadialSpinTransfer.transfer 12 p *lead p 12
  | 2,5=>MellinOddKKSecondSpinTransfer.transfer 10 p *lead p 10/2
  | q,l=>table p q l
theorem inherited (p:ℚ) {q l:ℕ} (d:q+l≤6) : candidate p q l=table p q l :=by
  unfold candidate;split <;> first | omega | rfl
def sourceTest (p q l:ℕ):Prop:=trial (candidate p) p q l=candidate p q l
instance (p q l:ℕ):Decidable (sourceTest p q l) := inferInstanceAs (Decidable (_=_))
theorem source_eq {p q l:ℕ} (E:sourceTest p q l):
    MellinOddKKTriangularReplay.cell p (candidate p) q l=candidate p q l :=by
  change trial (candidate p) p q l=_ at E
  rwa [MellinOddKKHigherRowCertificate.trial_exact] at E
end AdS4CFT3.MellinOddKKSeventhSpinCandidates
