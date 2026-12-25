import AdS4CFT3.MellinOddKKTwist27PhysicalCutResumed
import AdS4CFT3.MellinOddKKTwist29Charge15Depth0
import AdS4CFT3.MellinOddKKTwist29Charge15Depth1
import AdS4CFT3.MellinOddKKTwist29Charge15Depth2
import AdS4CFT3.MellinOddKKTwist29Charge15Depth3
import AdS4CFT3.MellinOddKKTwist29Charge15Depth4
import AdS4CFT3.MellinOddKKTwist29Charge15Depth5
import AdS4CFT3.MellinOddKKTwist29Charge15Depth6
import AdS4CFT3.MellinOddKKTwist29Charge15Depth7
/-!
# Entire new τ=29 charge 15 actual physical triangle

All new projected residual equations enter once. Previous lower
spectrum receipts are used at their original stated scope, while
radial induction handles all remaining same-diagonal ancestors.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge15Spectrum
open MellinOddKKTwist29SourceGrid (next15 row15)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKClosedTrialRows (trial advance)

/-- The exact restricted higher-charge physical sixth triangle
carried by the earlier archive; the new maximum channel is b=13. -/
abbrev Higher := ∀ b:ℕ, 6≤b → b≤13 → ∀ q l, q+l≤6 →
  spectrum (oddCharge b) q l=MellinOddKKSixthTriangle.table (oddCharge b) q l

theorem source (q:Fin 8):trial next15 15 q.val (7-q.val)=row15 q.val:=by
  fin_cases q
  · exact MellinOddKKTwist29Charge15Depth0.original
  · exact MellinOddKKTwist29Charge15Depth1.original
  · exact MellinOddKKTwist29Charge15Depth2.original
  · exact MellinOddKKTwist29Charge15Depth3.original
  · exact MellinOddKKTwist29Charge15Depth4.original
  · exact MellinOddKKTwist29Charge15Depth5.original
  · exact MellinOddKKTwist29Charge15Depth6.original
  · exact MellinOddKKTwist29Charge15Depth7.original

theorem literal:∀q l:Fin 7,q.val+l.val≤6→
    MellinOddKKSixthTriangle.table 15 q.val l.val=MellinOddKKTwist29SourceGrid.at15 q.val l.val:=by
  decide +kernel

theorem physical (high:Higher) (q l:ℕ) (bound:q+l≤7):
    spectrum 15 q l=next15 q l:=by
  apply advance (D:=7) (by norm_num) _ _ q l bound
  · intro i j low
    unfold next15 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    have A:=high 6 (by decide) (by decide) i j (by omega)
    rw [show oddCharge 6=15 by norm_num [oddCharge]] at A
    change spectrum 15 i j= _
    rw [A]
    exact literal ⟨i,by omega⟩ ⟨j,by omega⟩ (show i+j≤6 by omega)
  · intro i
    have E:=source i
    unfold next15 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact E

#print axioms physical

end AdS4CFT3.MellinOddKKTwist29Charge15Spectrum
