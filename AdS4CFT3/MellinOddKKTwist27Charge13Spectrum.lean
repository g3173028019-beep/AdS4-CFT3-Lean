import AdS4CFT3.MellinOddKKHigherOddArchive
import AdS4CFT3.MellinOddKKTwist27Charge13Depth0
import AdS4CFT3.MellinOddKKTwist27Charge13Depth1
import AdS4CFT3.MellinOddKKTwist27Charge13Depth2
import AdS4CFT3.MellinOddKKTwist27Charge13Depth3
import AdS4CFT3.MellinOddKKTwist27Charge13Depth4
import AdS4CFT3.MellinOddKKTwist27Charge13Depth5
import AdS4CFT3.MellinOddKKTwist27Charge13Depth6
import AdS4CFT3.MellinOddKKTwist27Charge13Depth7
/-!
# Entire new τ=27 charge 13 actual physical triangle

All new projected residual equations enter once. Previous lower
spectrum receipts are used at their original stated scope, while
radial induction handles all remaining same-diagonal ancestors.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge13Spectrum
open MellinOddKKTwist27SourceGrid (next13 row13)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherOddArchive (Archive)
open MellinOddKKClosedTrialRows (trial advance)

theorem source (q:Fin 8):trial next13 13 q.val (7-q.val)=row13 q.val:=by
  fin_cases q
  · exact MellinOddKKTwist27Charge13Depth0.original
  · exact MellinOddKKTwist27Charge13Depth1.original
  · exact MellinOddKKTwist27Charge13Depth2.original
  · exact MellinOddKKTwist27Charge13Depth3.original
  · exact MellinOddKKTwist27Charge13Depth4.original
  · exact MellinOddKKTwist27Charge13Depth5.original
  · exact MellinOddKKTwist27Charge13Depth6.original
  · exact MellinOddKKTwist27Charge13Depth7.original

theorem literal:∀q l:Fin 7,q.val+l.val≤6→
    MellinOddKKSixthTriangle.table 13 q.val l.val=MellinOddKKTwist27SourceGrid.at13 q.val l.val:=by
  decide +kernel

theorem physical (old:Archive) (q l:ℕ) (bound:q+l≤7):
    spectrum 13 q l=next13 q l:=by
  apply advance (D:=7) (by norm_num) _ _ q l bound
  · intro i j low
    unfold next13 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    have A:=old.at_charge 5 i j (by omega)
    rw [show ((13:ℕ):ℚ)=13 by norm_num] at A
    change spectrum 13 i j= _
    rw [A]
    exact literal ⟨i,by omega⟩ ⟨j,by omega⟩ (show i+j≤6 by omega)
  · intro i
    have E:=source i
    unfold next13 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact E

#print axioms physical

end AdS4CFT3.MellinOddKKTwist27Charge13Spectrum
