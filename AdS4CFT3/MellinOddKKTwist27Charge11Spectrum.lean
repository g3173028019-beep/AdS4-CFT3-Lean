import AdS4CFT3.MellinOddKKHigherOddArchive
import AdS4CFT3.MellinOddKKTwist27Charge11Depth0
import AdS4CFT3.MellinOddKKTwist27Charge11Depth1
import AdS4CFT3.MellinOddKKTwist27Charge11Depth2
import AdS4CFT3.MellinOddKKTwist27Charge11Depth3
import AdS4CFT3.MellinOddKKTwist27Charge11Depth4
import AdS4CFT3.MellinOddKKTwist27Charge11Depth5
import AdS4CFT3.MellinOddKKTwist27Charge11Depth6
import AdS4CFT3.MellinOddKKTwist27Charge11Depth7
import AdS4CFT3.MellinOddKKTwist27Charge11Depth8
import AdS4CFT3.MellinOddKKTwist25Charge11Spectrum
/-!
# Entire new τ=27 charge 11 actual physical triangle

All new projected residual equations enter once. Previous lower
spectrum receipts are used at their original stated scope, while
radial induction handles all remaining same-diagonal ancestors.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge11Spectrum
open MellinOddKKTwist27SourceGrid (next11 row11)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherOddArchive (Archive)
open MellinOddKKClosedTrialRows (trial advance)

theorem source (q:Fin 9):trial next11 11 q.val (8-q.val)=row11 q.val:=by
  fin_cases q
  · exact MellinOddKKTwist27Charge11Depth0.original
  · exact MellinOddKKTwist27Charge11Depth1.original
  · exact MellinOddKKTwist27Charge11Depth2.original
  · exact MellinOddKKTwist27Charge11Depth3.original
  · exact MellinOddKKTwist27Charge11Depth4.original
  · exact MellinOddKKTwist27Charge11Depth5.original
  · exact MellinOddKKTwist27Charge11Depth6.original
  · exact MellinOddKKTwist27Charge11Depth7.original
  · exact MellinOddKKTwist27Charge11Depth8.original

theorem physical (old:Archive) (q l:ℕ) (bound:q+l≤8):
    spectrum 11 q l=next11 q l:=by
  apply advance (D:=8) (by norm_num) _ _ q l bound
  · intro i j low
    unfold next11 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact MellinOddKKTwist25Charge11Spectrum.physical old i j (by omega)
  · intro i
    have E:=source i
    unfold next11 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact E

#print axioms physical

end AdS4CFT3.MellinOddKKTwist27Charge11Spectrum
