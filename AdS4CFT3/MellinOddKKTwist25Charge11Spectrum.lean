import AdS4CFT3.MellinOddKKHigherOddArchive
import AdS4CFT3.MellinOddKKTwist25Charge11Depth0
import AdS4CFT3.MellinOddKKTwist25Charge11Depth1
import AdS4CFT3.MellinOddKKTwist25Charge11Depth2
import AdS4CFT3.MellinOddKKTwist25Charge11Depth3
import AdS4CFT3.MellinOddKKTwist25Charge11Depth4
import AdS4CFT3.MellinOddKKTwist25Charge11Depth5
import AdS4CFT3.MellinOddKKTwist25Charge11Depth6
import AdS4CFT3.MellinOddKKTwist25Charge11Depth7
/-!
# Entire new τ=25 charge 11 actual physical triangle

All new projected residual equations enter once. Previous lower
spectrum receipts are used at their original stated scope, while
radial induction handles all remaining same-diagonal ancestors.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge11Spectrum
open MellinOddKKTwist25SourceGrid (next11 row11)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherOddArchive (Archive)
open MellinOddKKClosedTrialRows (trial advance)

theorem source (q:Fin 8):trial next11 11 q.val (7-q.val)=row11 q.val:=by
  fin_cases q
  · exact MellinOddKKTwist25Charge11Depth0.original
  · exact MellinOddKKTwist25Charge11Depth1.original
  · exact MellinOddKKTwist25Charge11Depth2.original
  · exact MellinOddKKTwist25Charge11Depth3.original
  · exact MellinOddKKTwist25Charge11Depth4.original
  · exact MellinOddKKTwist25Charge11Depth5.original
  · exact MellinOddKKTwist25Charge11Depth6.original
  · exact MellinOddKKTwist25Charge11Depth7.original

theorem literal:∀q l:Fin 7,q.val+l.val≤6→
    MellinOddKKSixthTriangle.table 11 q.val l.val=MellinOddKKTwist25SourceGrid.at11 q.val l.val:=by
  decide +kernel

theorem physical (old:Archive) (q l:ℕ) (bound:q+l≤7):
    spectrum 11 q l=next11 q l:=by
  apply advance (D:=7) (by norm_num) _ _ q l bound
  · intro i j low
    unfold next11 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    have A:=old.at_charge 4 i j (by omega)
    rw [show ((11:ℕ):ℚ)=11 by norm_num] at A
    change spectrum 11 i j= _
    rw [A]
    exact literal ⟨i,by omega⟩ ⟨j,by omega⟩ (show i+j≤6 by omega)
  · intro i
    have E:=source i
    unfold next11 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact E

#print axioms physical

end AdS4CFT3.MellinOddKKTwist25Charge11Spectrum
