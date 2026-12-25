import AdS4CFT3.MellinOddKKFiniteGammaArithmetic
/-! # Finite charge drift of the connected second radial response at J=0
The order-two excess is positive and remains strictly below its
large-charge offset. The sign of the lattice increment is certified
without differentiating or fitting the physical odd-charge sequence. -/
namespace AdS4CFT3.MellinOddKKConnectedVarianceJ0
open MellinOddKKFiniteGammaArithmetic (rawAt k2 horner horner_positive)
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
private def model (p:ℚ):ℚ := (1288*p^7+24744*p^6+185804*p^5+642053*p^4+714537*p^3-1522229*p^2-4824549*p-3561408)/(45*(p+1)^2*(p+3)*(2*p+7)^2*(2*p+9)*(2*p+11))
def excess (p:ℚ):ℚ := k2 (rawAt p 0)-p
theorem model_eq {p:ℚ} (h:1<p) : excess p=model p := by
  have z:0<p:=by linarith
  change ((2:ℚ)*(2*(p-1)*(p+2)*(3*p+14)*(5*p^2+40*p+72)/(15*(p+3)*(2*p+9)*(2*p+11)))/(1)-((1:ℚ)*(2*(p-1)*(p+2)*(3*p+10)/(3*(p+1)*(2*p+7)))/(1))*((1:ℚ)*(2*(p-1)*(p+2)*(3*p+10)/(3*(p+1)*(2*p+7)))/(1)))-p=_
  unfold model
  field_simp (disch:=positivity) <;> ring
private def aboveRows : List ℤ := [105569280,192576336,126383170,42154773,7986713,874628,51792,1288]
private def aboveDen (p:ℚ):ℚ := 45*(p+1)^2*(p+3)*(2*p+7)^2*(2*p+9)*(2*p+11)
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
private def belowRows : List ℤ := [454937760,431016864,170099838,35834933,4255258,270328,7184]
private def belowDen (p:ℚ):ℚ := 90*(p+1)^2*(p+3)*(2*p+7)^2*(2*p+9)*(2*p+11)
private theorem below_formula {p:ℚ} (h:1<p) : 161/90-excess p = horner belowRows (p-3)/belowDen p := by
  have z:0<p:=by linarith
  rw [model_eq h]
  unfold model belowRows belowDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem below_positive {p:ℚ} (hp:3≤p) : 0<161/90-excess p := by
  rw [below_formula (by linarith)]
  have z:0<p:=by linarith
  apply div_pos (horner_positive (sub_nonneg.mpr hp) (by decide) (by decide))
  unfold belowDen;positivity
private def jumpRows : List ℤ := [26174185228800,35778784335552,21924432267968,7939918931896,1884090866104,306454888870,34642497380,2690429944,137523216,4181568,57472]
private def jumpDen (p:ℚ):ℚ := 45*(p+1)^2*(p+3)^2*(p+5)*(2*p+7)^2*(2*p+9)*(2*p+11)^2*(2*p+13)*(2*p+15)
private theorem jump_formula {p:ℚ} (h:1<p) : excess (p+2)-excess p = horner jumpRows (p-3)/jumpDen p := by
  have z:0<p:=by linarith
  rw [model_eq (by linarith : 1<p+2),model_eq h]
  unfold model jumpRows jumpDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem jump_positive {p:ℚ} (hp:3≤p) : 0<excess (p+2)-excess p := by
  rw [jump_formula (by linarith)]
  have z:0<p:=by linarith
  apply div_pos (horner_positive (sub_nonneg.mpr hp) (by decide) (by decide))
  unfold jumpDen;positivity
/-- Physical lattice step p→p+2. The assertion counts only the finite
spin window, not arbitrary spin or an unmeasured outer radial cell. -/
theorem sign (b:ℕ) :
    (False → excess ((2*(b:ℚ)+3)+2)<excess (2*(b:ℚ)+3)) ∧
    (¬False → excess (2*(b:ℚ)+3)<excess ((2*(b:ℚ)+3)+2)) := by
  by_cases H:b<0
  · omega
  · have lo:(3:ℚ)≤2*(b:ℚ)+3:=by exact_mod_cast (show 3≤2*b+3 by omega)
    have j:=jump_positive lo
    exact ⟨False.elim,fun _=>sub_pos.mp j⟩
end AdS4CFT3.MellinOddKKConnectedVarianceJ0
