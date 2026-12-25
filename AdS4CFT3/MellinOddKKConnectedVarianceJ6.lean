import AdS4CFT3.MellinOddKKFiniteGammaArithmetic
/-! # Finite charge drift of the connected second radial response at J=6
The order-two excess is positive and remains strictly below its
large-charge offset. The sign of the lattice increment is certified
without differentiating or fitting the physical odd-charge sequence. -/
namespace AdS4CFT3.MellinOddKKConnectedVarianceJ6
open MellinOddKKFiniteGammaArithmetic (rawAt k2 horner horner_positive)
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
private def model (p:ℚ):ℚ := (118792*p^9+7994856*p^8+245856476*p^7+4519075409*p^6+53269054281*p^5+394922503207*p^4+1656091055091*p^3+2763654381504*p^2-2192411045376*p-5721981834240)/(3825*p^2*(p+13)^2*(p+15)*(2*p+19)^2*(2*p+21)*(2*p+23))
def excess (p:ℚ):ℚ := k2 (rawAt p 3)-p
theorem model_eq {p:ℚ} (h:1<p) : excess p=model p := by
  have z:0<p:=by linarith
  change ((2:ℚ)*(2048*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(255*p^3+6358*p^2+47360*p+91488)/(58905*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(2*p+21)*(2*p+23)))/(1024*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10) / (231*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)))-((1:ℚ)*(2048*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(15*p+142)/ (3465*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(2*p+19)))/(1024*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10) / (231*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11))))*((1:ℚ)*(2048*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(15*p+142)/ (3465*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(2*p+19)))/(1024*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10) / (231*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)))))-p=_
  unfold model
  field_simp (disch:=positivity) <;> ring
private def aboveRows : List ℤ := [106108122420000,131319881154000,60294759657750,14442748156545,2085335874433,194379899031,11966185373,476221628,11202240,118792]
private def aboveDen (p:ℚ):ℚ := 3825*p^2*(p+13)^2*(p+15)*(2*p+19)^2*(2*p+21)*(2*p+23)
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
private def belowRows : List ℤ := [89149555800000,84009810074400,40179775912146,10841062170177,1713033348354,161901453425,9021420994,273727768,3492176]
private def belowDen (p:ℚ):ℚ := 7650*p^2*(p+13)^2*(p+15)*(2*p+19)^2*(2*p+21)*(2*p+23)
private theorem below_formula {p:ℚ} (h:1<p) : 14849/7650-excess p = horner belowRows (p-3)/belowDen p := by
  have z:0<p:=by linarith
  rw [model_eq h]
  unfold model belowRows belowDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem below_positive {p:ℚ} (hp:3≤p) : 0<14849/7650-excess p := by
  rw [below_formula (by linarith)]
  have z:0<p:=by linarith
  apply div_pos (horner_positive (sub_nonneg.mpr hp) (by decide) (by decide))
  unfold belowDen;positivity
private def jumpRows : List ℤ := [97368645799409211360000,850499753108517868392000,616921456260124818594400,209322489592731780059000,43070890613955318992848,5979039887460356455926,591277175711616291860,42878108421160040548,2310216560799667864,92539900000969462,2723540365760852,57275921944632,815444619088,7047666752,27937408]
private def jumpDen (p:ℚ):ℚ := 3825*p^2*(p+2)^2*(p+13)^2*(p+15)^2*(p+17)*(2*p+19)^2*(2*p+21)*(2*p+23)^2*(2*p+25)*(2*p+27)
private theorem jump_formula {p:ℚ} (h:1<p) : excess (p+2)-excess p = horner jumpRows (p-11)/jumpDen p := by
  have z:0<p:=by linarith
  rw [model_eq (by linarith : 1<p+2),model_eq h]
  unfold model jumpRows jumpDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem jump_positive {p:ℚ} (hp:11≤p) : 0<excess (p+2)-excess p := by
  rw [jump_formula (by linarith)]
  have z:0<p:=by linarith
  apply div_pos (horner_positive (sub_nonneg.mpr hp) (by decide) (by decide))
  unfold jumpDen;positivity
/-- Physical lattice step p→p+2. The assertion counts only the finite
spin window, not arbitrary spin or an unmeasured outer radial cell. -/
theorem sign (b:ℕ) :
    ((1≤b ∧ b≤3) → excess ((2*(b:ℚ)+3)+2)<excess (2*(b:ℚ)+3)) ∧
    (¬(1≤b ∧ b≤3) → excess (2*(b:ℚ)+3)<excess ((2*(b:ℚ)+3)+2)) := by
  by_cases H:b<4
  · interval_cases b <;> decide +kernel
  · have lo:(11:ℚ)≤2*(b:ℚ)+3:=by exact_mod_cast (show 11≤2*b+3 by omega)
    have j:=jump_positive lo
    exact ⟨fun h=>by omega,fun _=>sub_pos.mp j⟩
end AdS4CFT3.MellinOddKKConnectedVarianceJ6
