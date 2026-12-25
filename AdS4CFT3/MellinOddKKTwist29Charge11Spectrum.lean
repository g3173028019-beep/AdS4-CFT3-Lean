import AdS4CFT3.MellinOddKKTwist27PhysicalCutResumed
import AdS4CFT3.MellinOddKKTwist29Charge11Depth0
import AdS4CFT3.MellinOddKKTwist29Charge11Depth1
import AdS4CFT3.MellinOddKKTwist29Charge11Depth2
import AdS4CFT3.MellinOddKKTwist29Charge11Depth3
import AdS4CFT3.MellinOddKKTwist29Charge11Depth4
import AdS4CFT3.MellinOddKKTwist29Charge11Depth5
import AdS4CFT3.MellinOddKKTwist29Charge11Depth6
import AdS4CFT3.MellinOddKKTwist29Charge11Depth7
import AdS4CFT3.MellinOddKKTwist29Charge11Depth8
import AdS4CFT3.MellinOddKKTwist29Charge11Depth9
/-!
# Entire new τ=29 charge 11 actual physical triangle

All new projected residual equations enter once. Previous lower
spectrum receipts are used at their original stated scope, while
radial induction handles all remaining same-diagonal ancestors.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge11Spectrum
open MellinOddKKTwist29SourceGrid (next11 row11)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKTwist27SpectrumResumed (Earlier SavedRows)
open MellinOddKKTwist27NewRowsResumed (SavedPieces rows)
open MellinOddKKClosedTrialRows (trial advance)

theorem source (q:Fin 10):trial next11 11 q.val (9-q.val)=row11 q.val:=by
  fin_cases q
  · exact MellinOddKKTwist29Charge11Depth0.original
  · exact MellinOddKKTwist29Charge11Depth1.original
  · exact MellinOddKKTwist29Charge11Depth2.original
  · exact MellinOddKKTwist29Charge11Depth3.original
  · exact MellinOddKKTwist29Charge11Depth4.original
  · exact MellinOddKKTwist29Charge11Depth5.original
  · exact MellinOddKKTwist29Charge11Depth6.original
  · exact MellinOddKKTwist29Charge11Depth7.original
  · exact MellinOddKKTwist29Charge11Depth8.original
  · exact MellinOddKKTwist29Charge11Depth9.original

theorem physical (old:Earlier) (saved:SavedRows) (q l:ℕ) (bound:q+l≤9):
    spectrum 11 q l=next11 q l:=by
  apply advance (D:=9) (by norm_num) _ _ q l bound
  · intro i j low
    unfold next11 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact MellinOddKKTwist27SpectrumResumed.physical11 old saved i j (by omega)
  · intro i
    have E:=source i
    unfold next11 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact E

#print axioms physical

end AdS4CFT3.MellinOddKKTwist29Charge11Spectrum
