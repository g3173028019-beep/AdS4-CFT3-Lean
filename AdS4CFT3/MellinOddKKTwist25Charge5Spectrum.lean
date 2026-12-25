import AdS4CFT3.MellinOddKKHigherOddArchive
import AdS4CFT3.MellinOddKKTwist25Charge5Depth0
import AdS4CFT3.MellinOddKKTwist25Charge5Depth1
import AdS4CFT3.MellinOddKKTwist25Charge5Depth2
import AdS4CFT3.MellinOddKKTwist25Charge5Depth3
import AdS4CFT3.MellinOddKKTwist25Charge5Depth4
import AdS4CFT3.MellinOddKKTwist25Charge5Depth5
import AdS4CFT3.MellinOddKKTwist25Charge5Depth6
import AdS4CFT3.MellinOddKKTwist25Charge5Depth7
import AdS4CFT3.MellinOddKKTwist25Charge5Depth8
import AdS4CFT3.MellinOddKKTwist25Charge5Depth9
import AdS4CFT3.MellinOddKKTwist25Charge5Depth10
/-!
# Entire new τ=25 charge 5 actual physical triangle

All new projected residual equations enter once. Previous lower
spectrum receipts are used at their original stated scope, while
radial induction handles all remaining same-diagonal ancestors.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge5Spectrum
open MellinOddKKTwist25SourceGrid (next5 row5)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherOddArchive (Archive)
open MellinOddKKClosedTrialRows (trial advance)

theorem source (q:Fin 11):trial next5 5 q.val (10-q.val)=row5 q.val:=by
  fin_cases q
  · exact MellinOddKKTwist25Charge5Depth0.original
  · exact MellinOddKKTwist25Charge5Depth1.original
  · exact MellinOddKKTwist25Charge5Depth2.original
  · exact MellinOddKKTwist25Charge5Depth3.original
  · exact MellinOddKKTwist25Charge5Depth4.original
  · exact MellinOddKKTwist25Charge5Depth5.original
  · exact MellinOddKKTwist25Charge5Depth6.original
  · exact MellinOddKKTwist25Charge5Depth7.original
  · exact MellinOddKKTwist25Charge5Depth8.original
  · exact MellinOddKKTwist25Charge5Depth9.original
  · exact MellinOddKKTwist25Charge5Depth10.original

theorem physical (old:Archive) (q l:ℕ) (bound:q+l≤10):
    spectrum 5 q l=next5 q l:=by
  apply advance (D:=10) (by norm_num) _ _ q l bound
  · intro i j low
    unfold next5 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact old.five i j (by omega)
  · intro i
    have E:=source i
    unfold next5 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact E

#print axioms physical

end AdS4CFT3.MellinOddKKTwist25Charge5Spectrum
