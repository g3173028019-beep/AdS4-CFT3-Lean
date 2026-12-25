import AdS4CFT3.M2AllRankProtectedStressEightSlotTable
/-! An explicit left inverse for the sixty actual slot rows; thus no
multiplicity is counted twice. The code is only a finite pairing label. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot

def rowCode (f:Fin 8→Fin 8):ℕ := 1*(f 0).val + 8*(f 1).val + 64*(f 2).val + 512*(f 3).val + 4096*(f 4).val + 32768*(f 5).val + 262144*(f 6).val + 2097152*(f 7).val

def decode (n:ℕ):Fin 60 :=
  match n with
  | 11788826 => 0
  | 9925146 => 1
  | 11508770 => 2
  | 7806498 => 3
  | 9239594 => 4
  | 7401002 => 5
  | 10991666 => 6
  | 8780338 => 7
  | 3618874 => 8
  | 3271226 => 9
  | 11788371 => 10
  | 9924691 => 11
  | 11243939 => 12
  | 5706211 => 13
  | 8974763 => 14
  | 5300715 => 15
  | 10985779 => 16
  | 8745331 => 17
  | 3612987 => 18
  | 3236219 => 19
  | 11504724 => 20
  | 7802452 => 21
  | 11240348 => 22
  | 5702620 => 23
  | 6852524 => 24
  | 5017068 => 25
  | 6623092 => 26
  | 4557812 => 27
  | 2952572 => 28
  | 2722748 => 29
  | 9206869 => 30
  | 7368277 => 31
  | 8942493 => 32
  | 5268445 => 33
  | 6823845 => 34
  | 4988389 => 35
  | 6565685 => 36
  | 4471285 => 37
  | 2895165 => 38
  | 2636221 => 39
  | 10729558 => 40
  | 8518230 => 41
  | 10724126 => 42
  | 8483678 => 43
  | 6365030 => 44
  | 4299750 => 45
  | 6336302 => 46
  | 4241902 => 47
  | 2206526 => 48
  | 2177406 => 49
  | 1521751 => 50
  | 1174103 => 51
  | 1516319 => 52
  | 1139551 => 53
  | 859495 => 54
  | 629671 => 55
  | 830767 => 56
  | 571823 => 57
  | 371511 => 58
  | _ => 59

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem row_decode : ∀ k:Fin 60, decode (rowCode (row k))=k := by decide

theorem row_injective : Function.Injective row := by
  intro a b h
  have e:=congrArg (fun f=>decode (rowCode f)) h
  rw [row_decode,row_decode] at e
  exact e

end AdS4CFT3.M2AllRankProtectedStressEightSlot
