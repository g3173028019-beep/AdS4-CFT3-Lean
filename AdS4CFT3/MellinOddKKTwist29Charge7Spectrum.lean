import AdS4CFT3.MellinOddKKTwist27PhysicalCutResumed
import AdS4CFT3.MellinOddKKTwist29Charge7Depth0
import AdS4CFT3.MellinOddKKTwist29Charge7Depth1
import AdS4CFT3.MellinOddKKTwist29Charge7Depth2
import AdS4CFT3.MellinOddKKTwist29Charge7Depth3
import AdS4CFT3.MellinOddKKTwist29Charge7Depth4
import AdS4CFT3.MellinOddKKTwist29Charge7Depth5
import AdS4CFT3.MellinOddKKTwist29Charge7Depth6
import AdS4CFT3.MellinOddKKTwist29Charge7Depth7
import AdS4CFT3.MellinOddKKTwist29Charge7Depth8
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9
import AdS4CFT3.MellinOddKKTwist29Charge7Depth10
import AdS4CFT3.MellinOddKKTwist29Charge7Depth11
/-!
# Entire new τ=29 charge 7 actual physical triangle

All new projected residual equations enter once. Previous lower
spectrum receipts are used at their original stated scope, while
radial induction handles all remaining same-diagonal ancestors.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Spectrum
open MellinOddKKTwist29SourceGrid (next7 row7)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKTwist27SpectrumResumed (Earlier SavedRows)
open MellinOddKKTwist27NewRowsResumed (SavedPieces rows)
open MellinOddKKClosedTrialRows (trial advance)

theorem source (q:Fin 12):trial next7 7 q.val (11-q.val)=row7 q.val:=by
  fin_cases q
  · exact MellinOddKKTwist29Charge7Depth0.original
  · exact MellinOddKKTwist29Charge7Depth1.original
  · exact MellinOddKKTwist29Charge7Depth2.original
  · exact MellinOddKKTwist29Charge7Depth3.original
  · exact MellinOddKKTwist29Charge7Depth4.original
  · exact MellinOddKKTwist29Charge7Depth5.original
  · exact MellinOddKKTwist29Charge7Depth6.original
  · exact MellinOddKKTwist29Charge7Depth7.original
  · exact MellinOddKKTwist29Charge7Depth8.original
  · exact MellinOddKKTwist29Charge7Depth9.original
  · exact MellinOddKKTwist29Charge7Depth10.original
  · exact MellinOddKKTwist29Charge7Depth11.original

theorem physical (old:Earlier) (saved:SavedRows) (q l:ℕ) (bound:q+l≤11):
    spectrum 7 q l=next7 q l:=by
  apply advance (D:=11) (by norm_num) _ _ q l bound
  · intro i j low
    unfold next7 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact MellinOddKKTwist27SpectrumResumed.physical7 old saved i j (by omega)
  · intro i
    have E:=source i
    unfold next7 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact E

#print axioms physical

end AdS4CFT3.MellinOddKKTwist29Charge7Spectrum
