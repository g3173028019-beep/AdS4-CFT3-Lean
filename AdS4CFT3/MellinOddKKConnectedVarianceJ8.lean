import AdS4CFT3.MellinOddKKFiniteGammaArithmetic
/-! # Finite charge drift of the connected second radial response at J=8
The order-two excess is positive and remains strictly below its
large-charge offset. The sign of the lattice increment is certified
without differentiating or fitting the physical odd-charge sequence. -/
namespace AdS4CFT3.MellinOddKKConnectedVarianceJ8
open MellinOddKKFiniteGammaArithmetic (rawAt k2 horner horner_positive)
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
private def model (p:ℚ):ℚ := (78936*p^9+6574904*p^8+251833988*p^7+5788729287*p^6+85309213923*p^5+788658819465*p^4+4130853445545*p^3+8986247076544*p^2-4535162580992*p-17475449241600)/(2527*p^2*(p+17)^2*(p+19)*(2*p+23)^2*(2*p+25)*(2*p+27))
def excess (p:ℚ):ℚ := k2 (rawAt p 4)-p
theorem model_eq {p:ℚ} (h:1<p) : excess p=model p := by
  have z:0<p:=by linarith
  change ((2:ℚ)*(65536*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(p+18)*(133*p^3+3850*p^2+32696*p+66896)/(855855*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(p+19)*(2*p+25)*(2*p+27)))/(32768*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)/ (6435*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)))-((1:ℚ)*(65536*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(19*p+218)/(122265*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(2*p+23)))/(32768*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)/ (6435*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15))))*((1:ℚ)*(65536*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(19*p+218)/(122265*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(2*p+23)))/(32768*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)/ (6435*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)))))-p=_
  unfold model
  field_simp (disch:=positivity) <;> ring
private def aboveRows : List ℤ := [250755269318400,290485518802480,120243828750838,25206756721683,3127455168843,247849840485,12913145691,435206948,8706176,78936]
private def aboveDen (p:ℚ):ℚ := 2527*p^2*(p+17)^2*(p+19)*(2*p+23)^2*(2*p+25)*(2*p+27)
private theorem above_formula {p:ℚ} (h:1<p) : excess p = horner aboveRows (p-3)/aboveDen p := by
  have z:0<p:=by linarith
  rw [model_eq h]
  unfold model aboveRows aboveDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem above_positive {p:ℚ} (hp:3≤p) : 0<excess p := by
  rw [above_formula (by linarith)]
  have z:0<p:=by linarith
  apply div_pos (horner_positive (sub_nonneg.mpr hp) (by decide) (by decide))
  unfold aboveDen;positivity
private def belowRows : List ℤ := [170818608338400,141900073963360,65208243126442,16651441736571,2412985437138,204413136291,10057343262,266738120,2953136]
private def belowDen (p:ℚ):ℚ := 5054*p^2*(p+17)^2*(p+19)*(2*p+23)^2*(2*p+25)*(2*p+27)
private theorem below_formula {p:ℚ} (h:1<p) : 9867/5054-excess p = horner belowRows (p-3)/belowDen p := by
  have z:0<p:=by linarith
  rw [model_eq h]
  unfold model belowRows belowDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem below_positive {p:ℚ} (hp:3≤p) : 0<9867/5054-excess p := by
  rw [below_formula (by linarith)]
  have z:0<p:=by linarith
  apply div_pos (horner_positive (sub_nonneg.mpr hp) (by decide) (by decide))
  unfold belowDen;positivity
private def jumpRows : List ℤ := [86899491543104048418261120,110748730634076494653523136,44639315000067548535275952,9565245662631660837478584,1300381767010050579466596,122037712373068353848050,8274457883116084730612,415392014428832294508,15603985054601428940,438189191737429506,9080982129032508,134963194895528,1362094011184,8366762688,23625088]
private def jumpDen (p:ℚ):ℚ := 2527*p^2*(p+2)^2*(p+17)^2*(p+19)^2*(p+21)*(2*p+23)^2*(2*p+25)*(2*p+27)^2*(2*p+29)*(2*p+31)
private theorem jump_formula {p:ℚ} (h:1<p) : excess (p+2)-excess p = horner jumpRows (p-17)/jumpDen p := by
  have z:0<p:=by linarith
  rw [model_eq (by linarith : 1<p+2),model_eq h]
  unfold model jumpRows jumpDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem jump_positive {p:ℚ} (hp:17≤p) : 0<excess (p+2)-excess p := by
  rw [jump_formula (by linarith)]
  have z:0<p:=by linarith
  apply div_pos (horner_positive (sub_nonneg.mpr hp) (by decide) (by decide))
  unfold jumpDen;positivity
/-- Physical lattice step p→p+2. The assertion counts only the finite
spin window, not arbitrary spin or an unmeasured outer radial cell. -/
theorem sign (b:ℕ) :
    ((1≤b ∧ b≤6) → excess ((2*(b:ℚ)+3)+2)<excess (2*(b:ℚ)+3)) ∧
    (¬(1≤b ∧ b≤6) → excess (2*(b:ℚ)+3)<excess ((2*(b:ℚ)+3)+2)) := by
  by_cases H:b<7
  · interval_cases b <;> decide +kernel
  · have lo:(17:ℚ)≤2*(b:ℚ)+3:=by exact_mod_cast (show 17≤2*b+3 by omega)
    have j:=jump_positive lo
    exact ⟨fun h=>by omega,fun _=>sub_pos.mp j⟩
end AdS4CFT3.MellinOddKKConnectedVarianceJ8
