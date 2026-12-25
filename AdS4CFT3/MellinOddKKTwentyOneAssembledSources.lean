import AdS4CFT3.MellinOddKKPhysicalDiagonalGraft
import AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSeven
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFour
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFive
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSix
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSeven
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEight
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthFour
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthFive
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSix
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSeven
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthEight
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthNine
/-!
# Complete τ=21 physical shell after CP51's named lower receipts

The twelve new source functions are imported directly. Only the
fifteen formerly checked sources and three earlier lower triangular
spectra enter as abstract evidence, so the closure can be checked
without recompiling the archived angular-node bank.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneAssembledSources
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKPhysicalDiagonalGraft (diagonal)
open MellinOddKKTwentyOneSourceGrid
open MellinOddKKNineteenIntegerChargeGrid (at3 at5)

structure Earlier where
  below7:∀q l,q+l<7→spectrum 7 q l=atSeven q l
  p7q0:trial grid7 7 0 7=row7 0
  p7q1:trial grid7 7 1 6=row7 1
  p7q2:trial grid7 7 2 5=row7 2
  p7q3:trial grid7 7 3 4=row7 3
  p7q4:trial grid7 7 4 3=row7 4
  p7q5:trial grid7 7 5 2=row7 5
  p7q6:trial grid7 7 6 1=row7 6
  below5:∀q l,q+l<8→spectrum 5 q l=at5 q l
  p5q0:trial grid5 5 0 8=row5 0
  p5q1:trial grid5 5 1 7=row5 1
  p5q2:trial grid5 5 2 6=row5 2
  p5q3:trial grid5 5 3 5=row5 3
  below3:∀q l,q+l<9→spectrum 3 q l=at3 q l
  p3q0:trial grid3 3 0 9=row3 0
  p3q1:trial grid3 3 1 8=row3 1
  p3q2:trial grid3 3 2 7=row3 2
  p3q3:trial grid3 3 3 6=row3 3

theorem source7 (h:Earlier) (q:Fin 8):
    trial grid7 7 q.val (7-q.val)=row7 q.val:=by
  fin_cases q
  · exact h.p7q0
  · exact h.p7q1
  · exact h.p7q2
  · exact h.p7q3
  · exact h.p7q4
  · exact h.p7q5
  · exact h.p7q6
  · exact MellinOddKKTwentyOneCharge7DepthSeven.original

theorem spectrum7 (h:Earlier) (q l:ℕ) (bound:q+l≤7):
    spectrum 7 q l=grid7 q l:=by
  apply diagonal (D:=7) _ _ q l bound
  · intro i j lo;unfold grid7 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact h.below7 i j lo
  · intro i
    have S:=source7 h i
    unfold grid7 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact S

theorem source5 (h:Earlier) (q:Fin 9):
    trial grid5 5 q.val (8-q.val)=row5 q.val:=by
  fin_cases q
  · exact h.p5q0
  · exact h.p5q1
  · exact h.p5q2
  · exact h.p5q3
  · exact MellinOddKKTwentyOneCharge5DepthFour.original
  · exact MellinOddKKTwentyOneCharge5DepthFive.original
  · exact MellinOddKKTwentyOneCharge5DepthSix.original
  · exact MellinOddKKTwentyOneCharge5DepthSeven.original
  · exact MellinOddKKTwentyOneCharge5DepthEight.original

theorem spectrum5 (h:Earlier) (q l:ℕ) (bound:q+l≤8):
    spectrum 5 q l=grid5 q l:=by
  apply diagonal (D:=8) _ _ q l bound
  · intro i j lo;unfold grid5 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact h.below5 i j lo
  · intro i
    have S:=source5 h i
    unfold grid5 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact S

theorem source3 (h:Earlier) (q:Fin 10):
    trial grid3 3 q.val (9-q.val)=row3 q.val:=by
  fin_cases q
  · exact h.p3q0
  · exact h.p3q1
  · exact h.p3q2
  · exact h.p3q3
  · exact MellinOddKKTwentyOneCharge3DepthFour.original
  · exact MellinOddKKTwentyOneCharge3DepthFive.original
  · exact MellinOddKKTwentyOneCharge3DepthSix.original
  · exact MellinOddKKTwentyOneCharge3DepthSeven.original
  · exact MellinOddKKTwentyOneCharge3DepthEight.original
  · exact MellinOddKKTwentyOneCharge3DepthNine.original

theorem spectrum3 (h:Earlier) (q l:ℕ) (bound:q+l≤9):
    spectrum 3 q l=grid3 q l:=by
  apply diagonal (D:=9) _ _ q l bound
  · intro i j lo;unfold grid3 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact h.below3 i j lo
  · intro i
    have S:=source3 h i
    unfold grid3 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact S

theorem three_scalars (h:Earlier):
    spectrum 3 9 0=1018382060234/17179574451 ∧
    spectrum 5 8 0=2146798794602/4087477875 ∧
    spectrum 7 7 0=259532372748/148400525 :=
  ⟨spectrum3 h 9 0 (by decide),spectrum5 h 8 0 (by decide),spectrum7 h 7 0 (by decide)⟩

#print axioms spectrum3
#print axioms spectrum5
#print axioms spectrum7
end AdS4CFT3.MellinOddKKTwentyOneAssembledSources
