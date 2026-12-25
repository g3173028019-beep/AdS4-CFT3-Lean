import AdS4CFT3.MellinOddKKFiniteGammaArithmetic
/-! # Finite charge drift of the connected second radial response at J=2
The order-two excess is positive and remains strictly below its
large-charge offset. The sign of the lattice increment is certified
without differentiating or fitting the physical odd-charge sequence. -/
namespace AdS4CFT3.MellinOddKKConnectedVarianceJ2
open MellinOddKKFiniteGammaArithmetic (rawAt k2 horner horner_positive)
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
private def model (p:ℚ):ℚ := (1480*p^9+52264*p^8+810268*p^7+7235873*p^6+40336769*p^5+137627783*p^4+240803371*p^3+23473600*p^2-553906688*p-504591360)/(49*p^2*(p+5)^2*(p+7)*(2*p+11)^2*(2*p+13)*(2*p+15))
def excess (p:ℚ):ℚ := k2 (rawAt p 1)-p
theorem model_eq {p:ℚ} (h:1<p) : excess p=model p := by
  have z:0<p:=by linarith
  change ((2:ℚ)*(16*(p-1)*(p+2)*(p+4)*(p+6)*(7*p^3+118*p^2+624*p+992)/ (21*(p+3)*(p+5)*(p+7)*(2*p+13)*(2*p+15)))/(8*p*(p+2)/(3*(p+1)*(p+3)))-((1:ℚ)*(16*(p-1)*(p+2)^2*(p+4)*(7*p+38)/(21*(p+1)*(p+3)*(p+5)*(2*p+11)))/(8*p*(p+2)/(3*(p+1)*(p+3))))*((1:ℚ)*(16*(p-1)*(p+2)^2*(p+4)*(7*p+38)/(21*(p+1)*(p+3)*(p+5)*(2*p+11)))/(8*p*(p+2)/(3*(p+1)*(p+3)))))-p=_
  unfold model
  field_simp (disch:=positivity) <;> ring
private def aboveRows : List ℤ := [32915369760,52975321840,34623251278,12528964969,2826876953,417851183,40778669,2544124,92224,1480]
private def aboveDen (p:ℚ):ℚ := 49*p^2*(p+5)^2*(p+7)*(2*p+11)^2*(2*p+13)*(2*p+15)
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
private def belowRows : List ℤ := [57044662080,72521212480,41239461994,13366049657,2665094474,332908409,25404482,1083352,19792]
private def belowDen (p:ℚ):ℚ := 98*p^2*(p+5)^2*(p+7)*(2*p+11)^2*(2*p+13)*(2*p+15)
private theorem below_formula {p:ℚ} (h:1<p) : 185/98-excess p = horner belowRows (p-3)/belowDen p := by
  have z:0<p:=by linarith
  rw [model_eq h]
  unfold model belowRows belowDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem below_positive {p:ℚ} (hp:3≤p) : 0<185/98-excess p := by
  rw [below_formula (by linarith)]
  have z:0<p:=by linarith
  apply div_pos (horner_positive (sub_nonneg.mpr hp) (by decide) (by decide))
  unfold belowDen;positivity
private def jumpRows : List ℤ := [196597250825875200,320639163204451392,255583605567615456,133093301913862328,50304950663901168,14369720665617350,3141049006881620,525716863650116,67010025432952,6434293457734,456716275092,23208744952,797967184,16621120,158336]
private def jumpDen (p:ℚ):ℚ := 49*p^2*(p+2)^2*(p+5)^2*(p+7)^2*(p+9)*(2*p+11)^2*(2*p+13)*(2*p+15)^2*(2*p+17)*(2*p+19)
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
end AdS4CFT3.MellinOddKKConnectedVarianceJ2
