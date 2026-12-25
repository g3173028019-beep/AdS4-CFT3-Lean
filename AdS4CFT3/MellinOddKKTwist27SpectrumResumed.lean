import AdS4CFT3.MellinOddKKTwist27SourceGrid
import AdS4CFT3.MellinOddKKClosedTrialRows
/-!
# Reattachment of the original physical τ27 spectrum after artifact loss

The 55 historical fields below are precisely the checked named CP54 original
row exports recorded at CP54 freeze (new/modified hashes in that ledger). The
eight remaining equations form a separate interface, discharged by the
new CP55 residual certificates. No numerical band, spectrum or optical
cut is assumed without its exact receipt. Earlier bounds are the exact
previous physical spectrum statements consumed by the original τ27 proofs.
-/
namespace AdS4CFT3.MellinOddKKTwist27SpectrumResumed
open MellinOddKKTwist27SourceGrid
open MellinOddKKClosedTrialRows (trial advance)
open MellinOddKKChargeReadout (spectrum)

structure SavedRows : Prop where
  /-- `MellinOddKKTwist27Charge3Depth0.original`. -/
  p3q0 : trial next3 3 0 12=row3 0
  /-- `MellinOddKKTwist27Charge3Depth1.original`. -/
  p3q1 : trial next3 3 1 11=row3 1
  /-- `MellinOddKKTwist27Charge3Depth2.original`. -/
  p3q2 : trial next3 3 2 10=row3 2
  /-- `MellinOddKKTwist27Charge3Depth3.original`. -/
  p3q3 : trial next3 3 3 9=row3 3
  /-- `MellinOddKKTwist27Charge3Depth4.original`. -/
  p3q4 : trial next3 3 4 8=row3 4
  /-- `MellinOddKKTwist27Charge3Depth5.original`. -/
  p3q5 : trial next3 3 5 7=row3 5
  /-- `MellinOddKKTwist27Charge3Depth6.original`. -/
  p3q6 : trial next3 3 6 6=row3 6
  /-- `MellinOddKKTwist27Charge5Depth0.original`. -/
  p5q0 : trial next5 5 0 11=row5 0
  /-- `MellinOddKKTwist27Charge5Depth1.original`. -/
  p5q1 : trial next5 5 1 10=row5 1
  /-- `MellinOddKKTwist27Charge5Depth2.original`. -/
  p5q2 : trial next5 5 2 9=row5 2
  /-- `MellinOddKKTwist27Charge5Depth3.original`. -/
  p5q3 : trial next5 5 3 8=row5 3
  /-- `MellinOddKKTwist27Charge5Depth4.original`. -/
  p5q4 : trial next5 5 4 7=row5 4
  /-- `MellinOddKKTwist27Charge5Depth5.original`. -/
  p5q5 : trial next5 5 5 6=row5 5
  /-- `MellinOddKKTwist27Charge5Depth6.original`. -/
  p5q6 : trial next5 5 6 5=row5 6
  /-- `MellinOddKKTwist27Charge5Depth7.original`. -/
  p5q7 : trial next5 5 7 4=row5 7
  /-- `MellinOddKKTwist27Charge5Depth8.original`. -/
  p5q8 : trial next5 5 8 3=row5 8
  /-- `MellinOddKKTwist27Charge5Depth9.original`. -/
  p5q9 : trial next5 5 9 2=row5 9
  /-- `MellinOddKKTwist27Charge7Depth0.original`. -/
  p7q0 : trial next7 7 0 10=row7 0
  /-- `MellinOddKKTwist27Charge7Depth1.original`. -/
  p7q1 : trial next7 7 1 9=row7 1
  /-- `MellinOddKKTwist27Charge7Depth2.original`. -/
  p7q2 : trial next7 7 2 8=row7 2
  /-- `MellinOddKKTwist27Charge7Depth3.original`. -/
  p7q3 : trial next7 7 3 7=row7 3
  /-- `MellinOddKKTwist27Charge7Depth4.original`. -/
  p7q4 : trial next7 7 4 6=row7 4
  /-- `MellinOddKKTwist27Charge7Depth5.original`. -/
  p7q5 : trial next7 7 5 5=row7 5
  /-- `MellinOddKKTwist27Charge7Depth6.original`. -/
  p7q6 : trial next7 7 6 4=row7 6
  /-- `MellinOddKKTwist27Charge7Depth7.original`. -/
  p7q7 : trial next7 7 7 3=row7 7
  /-- `MellinOddKKTwist27Charge7Depth8.original`. -/
  p7q8 : trial next7 7 8 2=row7 8
  /-- `MellinOddKKTwist27Charge7Depth9.original`. -/
  p7q9 : trial next7 7 9 1=row7 9
  /-- `MellinOddKKTwist27Charge7Depth10.original`. -/
  p7q10 : trial next7 7 10 0=row7 10
  /-- `MellinOddKKTwist27Charge9Depth0.original`. -/
  p9q0 : trial next9 9 0 9=row9 0
  /-- `MellinOddKKTwist27Charge9Depth1.original`. -/
  p9q1 : trial next9 9 1 8=row9 1
  /-- `MellinOddKKTwist27Charge9Depth2.original`. -/
  p9q2 : trial next9 9 2 7=row9 2
  /-- `MellinOddKKTwist27Charge9Depth3.original`. -/
  p9q3 : trial next9 9 3 6=row9 3
  /-- `MellinOddKKTwist27Charge9Depth4.original`. -/
  p9q4 : trial next9 9 4 5=row9 4
  /-- `MellinOddKKTwist27Charge9Depth5.original`. -/
  p9q5 : trial next9 9 5 4=row9 5
  /-- `MellinOddKKTwist27Charge9Depth6.original`. -/
  p9q6 : trial next9 9 6 3=row9 6
  /-- `MellinOddKKTwist27Charge9Depth7.original`. -/
  p9q7 : trial next9 9 7 2=row9 7
  /-- `MellinOddKKTwist27Charge9Depth8.original`. -/
  p9q8 : trial next9 9 8 1=row9 8
  /-- `MellinOddKKTwist27Charge9Depth9.original`. -/
  p9q9 : trial next9 9 9 0=row9 9
  /-- `MellinOddKKTwist27Charge11Depth0.original`. -/
  p11q0 : trial next11 11 0 8=row11 0
  /-- `MellinOddKKTwist27Charge11Depth1.original`. -/
  p11q1 : trial next11 11 1 7=row11 1
  /-- `MellinOddKKTwist27Charge11Depth2.original`. -/
  p11q2 : trial next11 11 2 6=row11 2
  /-- `MellinOddKKTwist27Charge11Depth3.original`. -/
  p11q3 : trial next11 11 3 5=row11 3
  /-- `MellinOddKKTwist27Charge11Depth4.original`. -/
  p11q4 : trial next11 11 4 4=row11 4
  /-- `MellinOddKKTwist27Charge11Depth5.original`. -/
  p11q5 : trial next11 11 5 3=row11 5
  /-- `MellinOddKKTwist27Charge11Depth6.original`. -/
  p11q6 : trial next11 11 6 2=row11 6
  /-- `MellinOddKKTwist27Charge11Depth7.original`. -/
  p11q7 : trial next11 11 7 1=row11 7
  /-- `MellinOddKKTwist27Charge11Depth8.original`. -/
  p11q8 : trial next11 11 8 0=row11 8
  /-- `MellinOddKKTwist27Charge13Depth0.original`. -/
  p13q0 : trial next13 13 0 7=row13 0
  /-- `MellinOddKKTwist27Charge13Depth1.original`. -/
  p13q1 : trial next13 13 1 6=row13 1
  /-- `MellinOddKKTwist27Charge13Depth2.original`. -/
  p13q2 : trial next13 13 2 5=row13 2
  /-- `MellinOddKKTwist27Charge13Depth3.original`. -/
  p13q3 : trial next13 13 3 4=row13 3
  /-- `MellinOddKKTwist27Charge13Depth4.original`. -/
  p13q4 : trial next13 13 4 3=row13 4
  /-- `MellinOddKKTwist27Charge13Depth5.original`. -/
  p13q5 : trial next13 13 5 2=row13 5
  /-- `MellinOddKKTwist27Charge13Depth6.original`. -/
  p13q6 : trial next13 13 6 1=row13 6
  /-- `MellinOddKKTwist27Charge13Depth7.original`. -/
  p13q7 : trial next13 13 7 0=row13 7

structure NewRows : Prop where
  p3q7 : trial next3 3 7 5=row3 7
  p3q8 : trial next3 3 8 4=row3 8
  p3q9 : trial next3 3 9 3=row3 9
  p3q10 : trial next3 3 10 2=row3 10
  p3q11 : trial next3 3 11 1=row3 11
  p3q12 : trial next3 3 12 0=row3 12
  p5q10 : trial next5 5 10 1=row5 10
  p5q11 : trial next5 5 11 0=row5 11

structure Earlier : Prop where
  p3 : ∀q l, q+l<12 → spectrum 3 q l=MellinOddKKTwist25SourceGrid.next3 q l
  p5 : ∀q l, q+l<11 → spectrum 5 q l=MellinOddKKTwist25SourceGrid.next5 q l
  p7 : ∀q l, q+l<10 → spectrum 7 q l=MellinOddKKTwist25SourceGrid.next7 q l
  p9 : ∀q l, q+l<9 → spectrum 9 q l=MellinOddKKTwist25SourceGrid.next9 q l
  p11 : ∀q l, q+l<8 → spectrum 11 q l=MellinOddKKTwist25SourceGrid.next11 q l
  p13 : ∀q l, q+l<7 → spectrum 13 q l=at13 q l

theorem source3 (saved : SavedRows) (new : NewRows) (q : Fin 13) :
    trial next3 3 q.val (12-q.val)=row3 q.val := by
  fin_cases q
  · exact saved.p3q0
  · exact saved.p3q1
  · exact saved.p3q2
  · exact saved.p3q3
  · exact saved.p3q4
  · exact saved.p3q5
  · exact saved.p3q6
  · exact new.p3q7
  · exact new.p3q8
  · exact new.p3q9
  · exact new.p3q10
  · exact new.p3q11
  · exact new.p3q12

theorem physical3 (old : Earlier) (saved : SavedRows) (new : NewRows)
    (q l : ℕ) (bound : q+l≤12) : spectrum 3 q l=next3 q l := by
  apply advance (D:=12) (by norm_num) _ _ q l bound
  · intro i j h
    unfold next3 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact old.p3 i j h
  · intro i
    have E:=source3 saved new i
    unfold next3 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have := i.isLt; omega)]
    exact E
#print axioms physical3

theorem source5 (saved : SavedRows) (new : NewRows) (q : Fin 12) :
    trial next5 5 q.val (11-q.val)=row5 q.val := by
  fin_cases q
  · exact saved.p5q0
  · exact saved.p5q1
  · exact saved.p5q2
  · exact saved.p5q3
  · exact saved.p5q4
  · exact saved.p5q5
  · exact saved.p5q6
  · exact saved.p5q7
  · exact saved.p5q8
  · exact saved.p5q9
  · exact new.p5q10
  · exact new.p5q11

theorem physical5 (old : Earlier) (saved : SavedRows) (new : NewRows)
    (q l : ℕ) (bound : q+l≤11) : spectrum 5 q l=next5 q l := by
  apply advance (D:=11) (by norm_num) _ _ q l bound
  · intro i j h
    unfold next5 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact old.p5 i j h
  · intro i
    have E:=source5 saved new i
    unfold next5 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have := i.isLt; omega)]
    exact E
#print axioms physical5

theorem source7 (saved : SavedRows) (q : Fin 11) :
    trial next7 7 q.val (10-q.val)=row7 q.val := by
  fin_cases q
  · exact saved.p7q0
  · exact saved.p7q1
  · exact saved.p7q2
  · exact saved.p7q3
  · exact saved.p7q4
  · exact saved.p7q5
  · exact saved.p7q6
  · exact saved.p7q7
  · exact saved.p7q8
  · exact saved.p7q9
  · exact saved.p7q10

theorem physical7 (old : Earlier) (saved : SavedRows)
    (q l : ℕ) (bound : q+l≤10) : spectrum 7 q l=next7 q l := by
  apply advance (D:=10) (by norm_num) _ _ q l bound
  · intro i j h
    unfold next7 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact old.p7 i j h
  · intro i
    have E:=source7 saved i
    unfold next7 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have := i.isLt; omega)]
    exact E
#print axioms physical7

theorem source9 (saved : SavedRows) (q : Fin 10) :
    trial next9 9 q.val (9-q.val)=row9 q.val := by
  fin_cases q
  · exact saved.p9q0
  · exact saved.p9q1
  · exact saved.p9q2
  · exact saved.p9q3
  · exact saved.p9q4
  · exact saved.p9q5
  · exact saved.p9q6
  · exact saved.p9q7
  · exact saved.p9q8
  · exact saved.p9q9

theorem physical9 (old : Earlier) (saved : SavedRows)
    (q l : ℕ) (bound : q+l≤9) : spectrum 9 q l=next9 q l := by
  apply advance (D:=9) (by norm_num) _ _ q l bound
  · intro i j h
    unfold next9 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact old.p9 i j h
  · intro i
    have E:=source9 saved i
    unfold next9 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have := i.isLt; omega)]
    exact E
#print axioms physical9

theorem source11 (saved : SavedRows) (q : Fin 9) :
    trial next11 11 q.val (8-q.val)=row11 q.val := by
  fin_cases q
  · exact saved.p11q0
  · exact saved.p11q1
  · exact saved.p11q2
  · exact saved.p11q3
  · exact saved.p11q4
  · exact saved.p11q5
  · exact saved.p11q6
  · exact saved.p11q7
  · exact saved.p11q8

theorem physical11 (old : Earlier) (saved : SavedRows)
    (q l : ℕ) (bound : q+l≤8) : spectrum 11 q l=next11 q l := by
  apply advance (D:=8) (by norm_num) _ _ q l bound
  · intro i j h
    unfold next11 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact old.p11 i j h
  · intro i
    have E:=source11 saved i
    unfold next11 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have := i.isLt; omega)]
    exact E
#print axioms physical11

theorem source13 (saved : SavedRows) (q : Fin 8) :
    trial next13 13 q.val (7-q.val)=row13 q.val := by
  fin_cases q
  · exact saved.p13q0
  · exact saved.p13q1
  · exact saved.p13q2
  · exact saved.p13q3
  · exact saved.p13q4
  · exact saved.p13q5
  · exact saved.p13q6
  · exact saved.p13q7

theorem physical13 (old : Earlier) (saved : SavedRows)
    (q l : ℕ) (bound : q+l≤7) : spectrum 13 q l=next13 q l := by
  apply advance (D:=7) (by norm_num) _ _ q l bound
  · intro i j h
    unfold next13 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact old.p13 i j h
  · intro i
    have E:=source13 saved i
    unfold next13 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have := i.isLt; omega)]
    exact E
#print axioms physical13

end AdS4CFT3.MellinOddKKTwist27SpectrumResumed
