import AdS4CFT3.MellinOddKKHigherOddArchive
import AdS4CFT3.MellinOddKKTwist27Charge9Depth0
import AdS4CFT3.MellinOddKKTwist27Charge9Depth1
import AdS4CFT3.MellinOddKKTwist27Charge9Depth2
import AdS4CFT3.MellinOddKKTwist27Charge9Depth3
import AdS4CFT3.MellinOddKKTwist27Charge9Depth4
import AdS4CFT3.MellinOddKKTwist27Charge9Depth5
import AdS4CFT3.MellinOddKKTwist27Charge9Depth6
import AdS4CFT3.MellinOddKKTwist27Charge9Depth7
import AdS4CFT3.MellinOddKKTwist27Charge9Depth8
import AdS4CFT3.MellinOddKKTwist27Charge9Depth9
import AdS4CFT3.MellinOddKKTwist25Charge9Spectrum
/-!
# Entire new τ=27 charge 9 actual physical triangle

All new projected residual equations enter once. Previous lower
spectrum receipts are used at their original stated scope, while
radial induction handles all remaining same-diagonal ancestors.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge9Spectrum
open MellinOddKKTwist27SourceGrid (next9 row9)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherOddArchive (Archive)
open MellinOddKKClosedTrialRows (trial advance)

theorem source (q:Fin 10):trial next9 9 q.val (9-q.val)=row9 q.val:=by
  fin_cases q
  · exact MellinOddKKTwist27Charge9Depth0.original
  · exact MellinOddKKTwist27Charge9Depth1.original
  · exact MellinOddKKTwist27Charge9Depth2.original
  · exact MellinOddKKTwist27Charge9Depth3.original
  · exact MellinOddKKTwist27Charge9Depth4.original
  · exact MellinOddKKTwist27Charge9Depth5.original
  · exact MellinOddKKTwist27Charge9Depth6.original
  · exact MellinOddKKTwist27Charge9Depth7.original
  · exact MellinOddKKTwist27Charge9Depth8.original
  · exact MellinOddKKTwist27Charge9Depth9.original

theorem physical (old:Archive) (q l:ℕ) (bound:q+l≤9):
    spectrum 9 q l=next9 q l:=by
  apply advance (D:=9) (by norm_num) _ _ q l bound
  · intro i j low
    unfold next9 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact MellinOddKKTwist25Charge9Spectrum.physical old i j (by omega)
  · intro i
    have E:=source i
    unfold next9 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact E

#print axioms physical

end AdS4CFT3.MellinOddKKTwist27Charge9Spectrum
