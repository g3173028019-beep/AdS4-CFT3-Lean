import AdS4CFT3.MellinOddKKTwist27PhysicalCutResumed
import AdS4CFT3.MellinOddKKTwist29Charge3Depth0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth1
import AdS4CFT3.MellinOddKKTwist29Charge3Depth2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth3
import AdS4CFT3.MellinOddKKTwist29Charge3Depth4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth7
import AdS4CFT3.MellinOddKKTwist29Charge3Depth8
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13
/-!
# Entire new τ=29 charge 3 actual physical triangle

All new projected residual equations enter once. Previous lower
spectrum receipts are used at their original stated scope, while
radial induction handles all remaining same-diagonal ancestors.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Spectrum
open MellinOddKKTwist29SourceGrid (next3 row3)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKTwist27SpectrumResumed (Earlier SavedRows)
open MellinOddKKTwist27NewRowsResumed (SavedPieces rows)
open MellinOddKKClosedTrialRows (trial advance)

theorem source (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) (q:Fin 14):trial next3 3 q.val (13-q.val)=row3 q.val:=by
  fin_cases q
  · exact MellinOddKKTwist29Charge3Depth0.original C
  · exact MellinOddKKTwist29Charge3Depth1.original C
  · exact MellinOddKKTwist29Charge3Depth2.original C
  · exact MellinOddKKTwist29Charge3Depth3.original C
  · exact MellinOddKKTwist29Charge3Depth4.original C
  · exact MellinOddKKTwist29Charge3Depth5.original C
  · exact MellinOddKKTwist29Charge3Depth6.original C
  · exact MellinOddKKTwist29Charge3Depth7.original C
  · exact MellinOddKKTwist29Charge3Depth8.original C
  · exact MellinOddKKTwist29Charge3Depth9.original C
  · exact MellinOddKKTwist29Charge3Depth10.original C
  · exact MellinOddKKTwist29Charge3Depth11.original C
  · exact MellinOddKKTwist29Charge3Depth12.original C
  · exact MellinOddKKTwist29Charge3Depth13.original C

theorem physical (old:Earlier) (saved:SavedRows) (pieces:SavedPieces) (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) (q l:ℕ) (bound:q+l≤13):
    spectrum 3 q l=next3 q l:=by
  apply advance (D:=13) (by norm_num) _ _ q l bound
  · intro i j low
    unfold next3 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact MellinOddKKTwist27SpectrumResumed.physical3 old saved (rows pieces) i j (by omega)
  · intro i
    have E:=source C i
    unfold next3 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact E

#print axioms physical

end AdS4CFT3.MellinOddKKTwist29Charge3Spectrum
