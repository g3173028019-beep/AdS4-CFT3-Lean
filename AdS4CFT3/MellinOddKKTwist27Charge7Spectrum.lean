import AdS4CFT3.MellinOddKKHigherOddArchive
import AdS4CFT3.MellinOddKKTwist27Charge7Depth0
import AdS4CFT3.MellinOddKKTwist27Charge7Depth1
import AdS4CFT3.MellinOddKKTwist27Charge7Depth2
import AdS4CFT3.MellinOddKKTwist27Charge7Depth3
import AdS4CFT3.MellinOddKKTwist27Charge7Depth4
import AdS4CFT3.MellinOddKKTwist27Charge7Depth5
import AdS4CFT3.MellinOddKKTwist27Charge7Depth6
import AdS4CFT3.MellinOddKKTwist27Charge7Depth7
import AdS4CFT3.MellinOddKKTwist27Charge7Depth8
import AdS4CFT3.MellinOddKKTwist27Charge7Depth9
import AdS4CFT3.MellinOddKKTwist27Charge7Depth10
import AdS4CFT3.MellinOddKKTwist25Charge7Spectrum
/-!
# Entire new τ=27 charge 7 actual physical triangle

All new projected residual equations enter once. Previous lower
spectrum receipts are used at their original stated scope, while
radial induction handles all remaining same-diagonal ancestors.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge7Spectrum
open MellinOddKKTwist27SourceGrid (next7 row7)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherOddArchive (Archive)
open MellinOddKKClosedTrialRows (trial advance)

theorem source (q:Fin 11):trial next7 7 q.val (10-q.val)=row7 q.val:=by
  fin_cases q
  · exact MellinOddKKTwist27Charge7Depth0.original
  · exact MellinOddKKTwist27Charge7Depth1.original
  · exact MellinOddKKTwist27Charge7Depth2.original
  · exact MellinOddKKTwist27Charge7Depth3.original
  · exact MellinOddKKTwist27Charge7Depth4.original
  · exact MellinOddKKTwist27Charge7Depth5.original
  · exact MellinOddKKTwist27Charge7Depth6.original
  · exact MellinOddKKTwist27Charge7Depth7.original
  · exact MellinOddKKTwist27Charge7Depth8.original
  · exact MellinOddKKTwist27Charge7Depth9.original
  · exact MellinOddKKTwist27Charge7Depth10.original

theorem physical (old:Archive) (q l:ℕ) (bound:q+l≤10):
    spectrum 7 q l=next7 q l:=by
  apply advance (D:=10) (by norm_num) _ _ q l bound
  · intro i j low
    unfold next7 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact MellinOddKKTwist25Charge7Spectrum.physical old i j (by omega)
  · intro i
    have E:=source i
    unfold next7 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact E

#print axioms physical

end AdS4CFT3.MellinOddKKTwist27Charge7Spectrum
