import AdS4CFT3.MellinOddKKTwist27PhysicalCutResumed
import AdS4CFT3.MellinOddKKTwist29Charge13Depth0
import AdS4CFT3.MellinOddKKTwist29Charge13Depth1
import AdS4CFT3.MellinOddKKTwist29Charge13Depth2
import AdS4CFT3.MellinOddKKTwist29Charge13Depth3
import AdS4CFT3.MellinOddKKTwist29Charge13Depth4
import AdS4CFT3.MellinOddKKTwist29Charge13Depth5
import AdS4CFT3.MellinOddKKTwist29Charge13Depth6
import AdS4CFT3.MellinOddKKTwist29Charge13Depth7
import AdS4CFT3.MellinOddKKTwist29Charge13Depth8
/-!
# Entire new τ=29 charge 13 actual physical triangle

All new projected residual equations enter once. Previous lower
spectrum receipts are used at their original stated scope, while
radial induction handles all remaining same-diagonal ancestors.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge13Spectrum
open MellinOddKKTwist29SourceGrid (next13 row13)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKTwist27SpectrumResumed (Earlier SavedRows)
open MellinOddKKTwist27NewRowsResumed (SavedPieces rows)
open MellinOddKKClosedTrialRows (trial advance)

theorem source (q:Fin 9):trial next13 13 q.val (8-q.val)=row13 q.val:=by
  fin_cases q
  · exact MellinOddKKTwist29Charge13Depth0.original
  · exact MellinOddKKTwist29Charge13Depth1.original
  · exact MellinOddKKTwist29Charge13Depth2.original
  · exact MellinOddKKTwist29Charge13Depth3.original
  · exact MellinOddKKTwist29Charge13Depth4.original
  · exact MellinOddKKTwist29Charge13Depth5.original
  · exact MellinOddKKTwist29Charge13Depth6.original
  · exact MellinOddKKTwist29Charge13Depth7.original
  · exact MellinOddKKTwist29Charge13Depth8.original

theorem physical (old:Earlier) (saved:SavedRows) (q l:ℕ) (bound:q+l≤8):
    spectrum 13 q l=next13 q l:=by
  apply advance (D:=8) (by norm_num) _ _ q l bound
  · intro i j low
    unfold next13 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact MellinOddKKTwist27SpectrumResumed.physical13 old saved i j (by omega)
  · intro i
    have E:=source i
    unfold next13 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact E

#print axioms physical

end AdS4CFT3.MellinOddKKTwist29Charge13Spectrum
