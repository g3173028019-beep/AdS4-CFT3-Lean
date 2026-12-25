import AdS4CFT3.MellinOddKKFiniteGammaArithmetic
/-! # Finite charge drift of the connected second radial response at J=4
The order-two excess is positive and remains strictly below its
large-charge offset. The sign of the lattice increment is certified
without differentiating or fitting the physical odd-charge sequence. -/
namespace AdS4CFT3.MellinOddKKConnectedVarianceJ4
open MellinOddKKFiniteGammaArithmetic (rawAt k2 horner horner_positive)
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
private def model (p:ℚ):ℚ := (48392*p^9+2482984*p^8+57526700*p^7+789513837*p^6+6925507817*p^5+38181847091*p^4+117643976907*p^3+126409778752*p^2-189643094016*p-318028632064)/(1573*p^2*(p+9)^2*(p+11)*(2*p+15)^2*(2*p+17)*(2*p+19))
def excess (p:ℚ):ℚ := k2 (rawAt p 2)-p
theorem model_eq {p:ℚ} (h:1<p) : excess p=model p := by
  have z:0<p:=by linarith
  change ((2:ℚ)*(256*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)* (143*p^3+2990*p^2+19096*p+34096)/ (5005*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(2*p+17)*(2*p+19)))/(128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7)))-((1:ℚ)*(256*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(11*p+82)/ (385*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(2*p+15)))/(128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7))))*((1:ℚ)*(256*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(11*p+82)/ (385*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(2*p+15)))/(128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7)))))-p=_
  unfold model
  field_simp (disch:=positivity) <;> ring
private def aboveRows : List ℤ := [8921355322880,12164642818416,6424223154826,1825299290793,318571749377,36257463743,2733039561,132797324,3789568,48392]
private def aboveDen (p:ℚ):ℚ := 1573*p^2*(p+9)^2*(p+11)*(2*p+15)^2*(2*p+17)*(2*p+19)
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
private def belowRows : List ℤ := [9987920529440,10798387219584,5517266524390,1604298201393,280971301646,30144774713,1939808362,68794072,1034640]
private def belowDen (p:ℚ):ℚ := 3146*p^2*(p+9)^2*(p+11)*(2*p+15)^2*(2*p+17)*(2*p+19)
private theorem below_formula {p:ℚ} (h:1<p) : 6049/3146-excess p = horner belowRows (p-3)/belowDen p := by
  have z:0<p:=by linarith
  rw [model_eq h]
  unfold model belowRows belowDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem below_positive {p:ℚ} (hp:3≤p) : 0<6049/3146-excess p := by
  rw [below_formula (by linarith)]
  have z:0<p:=by linarith
  apply div_pos (horner_positive (sub_nonneg.mpr hp) (by decide) (by decide))
  unfold belowDen;positivity
private def jumpRows : List ℤ := [73670190800759175168,59843335703664180416,18311938014538681088,3614376181566332984,1526707763983838376,761858258005301366,237537878934134932,47340915317972452,6396552569121936,604169017882358,40144321880356,1845841191672,56062871184,1013795392,8277120]
private def jumpDen (p:ℚ):ℚ := 1573*p^2*(p+2)^2*(p+9)^2*(p+11)^2*(p+13)*(2*p+15)^2*(2*p+17)*(2*p+19)^2*(2*p+21)*(2*p+23)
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
end AdS4CFT3.MellinOddKKConnectedVarianceJ4
