import AdS4CFT3.MellinOddKKTenTraceP5R7Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP5R7
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP5R7Data
private theorem r0 : strip grid5 5 7 1 0 0 9=8712916795685789080792008634289/2367829601685136578059555485777920 := by
  rw [show strip grid5 5 7 1 0 0 9 = strip grid5 5 7 1 0 0 5+strip grid5 5 7 1 0 5 4 from partition_strip grid5 5 7 1 0 0 5 4, r0s0]
  rw [show strip grid5 5 7 1 0 5 4 = strip grid5 5 7 1 0 5 2+strip grid5 5 7 1 0 7 2 from partition_strip grid5 5 7 1 0 5 2 2, r0s5]
  rw [show strip grid5 5 7 1 0 7 2 = strip grid5 5 7 1 0 7 1+strip grid5 5 7 1 0 8 1 from partition_strip grid5 5 7 1 0 7 1 1, r0s7]
  rw [r0s8]
  norm_num
private theorem r1 : strip grid5 5 7 1 1 0 8=404568434363904903356279976629/36997337526330259032180554465280 := by
  rw [show strip grid5 5 7 1 1 0 8 = strip grid5 5 7 1 1 0 5+strip grid5 5 7 1 1 5 3 from partition_strip grid5 5 7 1 1 0 5 3, r1s0]
  rw [show strip grid5 5 7 1 1 5 3 = strip grid5 5 7 1 1 5 2+strip grid5 5 7 1 1 7 1 from partition_strip grid5 5 7 1 1 5 2 1, r1s5]
  rw [r1s7]
  norm_num
private theorem r2 : strip grid5 5 7 1 2 0 7=119229768133924976072609563139/7788913163437949269932748308480 := by
  rw [show strip grid5 5 7 1 2 0 7 = strip grid5 5 7 1 2 0 5+strip grid5 5 7 1 2 5 2 from partition_strip grid5 5 7 1 2 0 5 2, r2s0]
  rw [r2s5]
  norm_num
private theorem r3 : strip grid5 5 7 1 3 0 6=5546135551938481098713106721/432717397968774959440708239360 := by
  rw [show strip grid5 5 7 1 3 0 6 = strip grid5 5 7 1 3 0 5+strip grid5 5 7 1 3 5 1 from partition_strip grid5 5 7 1 3 0 5 1, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip grid5 5 7 1 4 0 5=26618048030288941873084615933/3894456581718974634966374154240 := r4s0
private theorem r5 : strip grid5 5 7 1 5 0 4=15094093407508209912150361/6569129532373980652020695040 := r5s0
private theorem r6 : strip grid5 5 7 1 6 0 3=29030440840140895081507/64880291677767710143414272 := r6s0
private theorem r7 : strip grid5 5 7 1 7 0 1=4803355164125/124509398956507136 := r7s0
private def totals : ℕ→ℚ
  | 0=>8712916795685789080792008634289/2367829601685136578059555485777920
  | 1=>404568434363904903356279976629/36997337526330259032180554465280
  | 2=>119229768133924976072609563139/7788913163437949269932748308480
  | 3=>5546135551938481098713106721/432717397968774959440708239360
  | 4=>26618048030288941873084615933/3894456581718974634966374154240
  | 5=>15094093407508209912150361/6569129532373980652020695040
  | 6=>29030440840140895081507/64880291677767710143414272
  | _=>0
theorem measured : trial grid5 5 7 1=row5 7:=by
  have e:∀i,i<7→strip grid5 5 7 1 i 0 (1+(7-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
  rw [assemble _ _ _ _ totals _ e r7]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP5R7
