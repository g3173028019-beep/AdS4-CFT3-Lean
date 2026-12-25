import AdS4CFT3.StripRTMutualInformation
/-! # Vacuum strip entropy and strong subadditivity
For overlapping strips with successive transverse widths a,b,c, RT area
comparisons yield the exact positive SSA difference. The conventional
positive AdS radius and Newton normalization preserve the inequality. -/
noncomputable section
namespace AdS4CFT3.StripRT
open Real

def entropyFinite (L G transverse w:ℝ):ℝ := L^2*transverse/(4*G)*finiteArea w

theorem finite_area_derivative {w:ℝ}(hw:0<w):
    HasDerivAt finiteArea (4*widthConstant^2/w^2) w:=by
  unfold finiteArea
  convert (hasDerivAt_const w (-4*widthConstant^2)).fun_div (hasDerivAt_id' w) hw.ne' using 1
  · simp

theorem finite_area_second {w:ℝ}(hw:0<w):
    HasDerivAt (fun x:ℝ=>4*widthConstant^2/x^2) (-8*widthConstant^2/w^3) w:=by
  convert (hasDerivAt_const w (4*widthConstant^2)).fun_div ((hasDerivAt_id' w).pow 2) (pow_ne_zero 2 hw.ne') using 1
  simp only [Pi.pow_apply, id_eq] ; field_simp [hw.ne'] <;> ring

theorem overlap_gap {a b c:ℝ}(ha:0<a)(hb:0<b)(hc:0<c):
    finiteArea (a+b)+finiteArea (b+c)-finiteArea (a+b+c)-finiteArea b =
      4*widthConstant^2*a*c*(a+2*b+c)/(b*(a+b)*(b+c)*(a+b+c)):=by
  unfold finiteArea
  field_simp [hb.ne',show a+b≠0 by positivity,show b+c≠0 by positivity,show a+b+c≠0 by positivity]
  <;> ring

theorem overlapping_strip_ssa {a b c L G transverse:ℝ}
    (ha:0<a)(hb:0<b)(hc:0<c)(hL:0<L)(hG:0<G)(ht:0<transverse):
    entropyFinite L G transverse (a+b+c)+entropyFinite L G transverse b <
      entropyFinite L G transverse (a+b)+entropyFinite L G transverse (b+c):=by
  have hp:0<4*widthConstant^2*a*c*(a+2*b+c)/(b*(a+b)*(b+c)*(a+b+c)):=by
    have :=widthConstant_pos;positivity
  rw [←overlap_gap ha hb hc] at hp
  have h:=mul_pos (show 0<L^2*transverse/(4*G) by positivity) hp
  unfold entropyFinite
  linarith

theorem strip_c_function {w L G transverse:ℝ}(hw:0<w):
    w^2*(L^2*transverse/(4*G)*(4*widthConstant^2/w^2))=
      L^2*transverse/G*widthConstant^2:=by
  field_simp [hw.ne']
  <;> ring

#print axioms finite_area_derivative
#print axioms finite_area_second
#print axioms overlapping_strip_ssa
#print axioms strip_c_function
end AdS4CFT3.StripRT
