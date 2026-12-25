import AdS4CFT3.MellinOddKKHigherOddArchive
import AdS4CFT3.MellinOddKKTwist25Charge3Depth0
import AdS4CFT3.MellinOddKKTwist25Charge3Depth1
import AdS4CFT3.MellinOddKKTwist25Charge3Depth2
import AdS4CFT3.MellinOddKKTwist25Charge3Depth3
import AdS4CFT3.MellinOddKKTwist25Charge3Depth4
import AdS4CFT3.MellinOddKKTwist25Charge3Depth5
import AdS4CFT3.MellinOddKKTwist25Charge3Depth6
import AdS4CFT3.MellinOddKKTwist25Charge3Depth7
import AdS4CFT3.MellinOddKKTwist25Charge3Depth8
import AdS4CFT3.MellinOddKKTwist25Charge3Depth9
import AdS4CFT3.MellinOddKKTwist25Charge3Depth10
import AdS4CFT3.MellinOddKKTwist25Charge3Depth11
/-!
# Entire new τ=25 charge 3 actual physical triangle

All new projected residual equations enter once. Previous lower
spectrum receipts are used at their original stated scope, while
radial induction handles all remaining same-diagonal ancestors.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge3Spectrum
open MellinOddKKTwist25SourceGrid (next3 row3)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherOddArchive (Archive)
open MellinOddKKClosedTrialRows (trial advance)

theorem source (q:Fin 12):trial next3 3 q.val (11-q.val)=row3 q.val:=by
  fin_cases q
  · exact MellinOddKKTwist25Charge3Depth0.original
  · exact MellinOddKKTwist25Charge3Depth1.original
  · exact MellinOddKKTwist25Charge3Depth2.original
  · exact MellinOddKKTwist25Charge3Depth3.original
  · exact MellinOddKKTwist25Charge3Depth4.original
  · exact MellinOddKKTwist25Charge3Depth5.original
  · exact MellinOddKKTwist25Charge3Depth6.original
  · exact MellinOddKKTwist25Charge3Depth7.original
  · exact MellinOddKKTwist25Charge3Depth8.original
  · exact MellinOddKKTwist25Charge3Depth9.original
  · exact MellinOddKKTwist25Charge3Depth10.original
  · exact MellinOddKKTwist25Charge3Depth11.original

theorem physical (old:Archive) (q l:ℕ) (bound:q+l≤11):
    spectrum 3 q l=next3 q l:=by
  apply advance (D:=11) (by norm_num) _ _ q l bound
  · intro i j low
    unfold next3 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact old.three i j (by omega)
  · intro i
    have E:=source i
    unfold next3 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact E

#print axioms physical

end AdS4CFT3.MellinOddKKTwist25Charge3Spectrum
