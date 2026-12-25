import AdS4CFT3.TwistedFlavorPairedPositive
import AdS4CFT3.TwistedIndependentRadial
/-! The wall-singular slope is bounded by the inverse angular clearance,
uniformly in the real pair separation. No spacing assumption is used. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Matrix Chamber Chamber.Homotopy Independent Baryonic
open scoped Matrix

theorem single_slope_cap (c s q:ℝ)(hc:|c|≤1)(hg:0 < |c-Real.sin q|):
    |(Complex.cosh (sa s q)/pole c (sa s q)).im| ≤
      3 * |Real.cos q| / (2 * |c-Real.sin q|) := by
  let u:=Real.cosh s-1
  let d:=|c-Real.sin q|
  let D:=Complex.normSq (pole c (sa s q))
  have hu:0≤u:=sub_nonneg.mpr (Real.one_le_cosh _)
  have dh:0<d:=hg
  have cm:c*Real.sin q≤1:=by
    calc
      _≤ |c*Real.sin q|:=le_abs_self _
      _= |c| * |Real.sin q|:=abs_mul _ _
      _≤1*1:=mul_le_mul hc (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) (abs_nonneg _) zero_le_one
      _=1:=by ring
  have de:D=d^2+u^2+2*u*(1-c*Real.sin q):=by
    unfold D d u
    rw [Complex.normSq_eq_norm_sq,poleNormSq,sq_abs]
    linear_combination (Real.sinh s)^2*(Real.sin_sq_add_cos_sq q)+
      (Real.sin q^2-1)*(Real.cosh_sq_sub_sinh_sq s)
  have dl:d^2+u^2≤D:=by rw [de];nlinarith [mul_nonneg hu (sub_nonneg.mpr cm)]
  have dp:0<D:=by nlinarith [sq_pos_of_pos dh,sq_nonneg u]
  have m:|Real.sin q-Real.cosh s*c|≤d+u:=by
    have e:Real.sin q-Real.cosh s*c = -(c-Real.sin q)-u*c:=by unfold u;ring
    rw [e,sub_eq_add_neg]
    calc
      _≤ |-(c-Real.sin q)|+ |- (u*c)|:=abs_add_le _ _
      _=d+u * |c|:=by rw [abs_neg,abs_neg,abs_mul,abs_of_nonneg hu]
      _≤d+u:=by nlinarith [mul_nonneg hu (sub_nonneg.mpr hc)]
  rw [part_im,abs_div,abs_of_pos dp,abs_mul]
  apply (div_le_div_iff₀ dp (by positivity : 0<2*d)).mpr
  have p1:2*d*(d+u)≤3*D:=by nlinarith [sq_nonneg (d-u),sq_nonneg u]
  have pm:=mul_le_mul_of_nonneg_left m (abs_nonneg (Real.cos q))
  have pp:=mul_le_mul_of_nonneg_left p1 (abs_nonneg (Real.cos q))
  nlinarith [mul_le_mul_of_nonneg_right pm (show 0≤2*d by positivity)]

theorem diagonal_dissipation {p:Region}{q:ℝ}(h:allowed p q):
    -(coeff p (sa 0 q)).im =
      Real.cos q*(1/(b p-Real.sin q)+1/(a p+Real.sin q)) := by
  have sr:=sin_range h
  have upper:0<b p-Real.sin q:=by linarith
  have lower:0<a p+Real.sin q:=by linarith
  rw [coeff,Complex.sub_im,part_im,part_im]
  simp only [Real.cosh_zero,one_mul]
  simp only [Complex.normSq_eq_norm_sq,poleNormSq,Real.sinh_zero,zero_mul,zero_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_add,Real.cosh_zero,one_mul]
  rw [show -a p-Real.sin q= -(a p+Real.sin q) by ring,neg_sq]
  field_simp
  ring

theorem dissipation_cap {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):
    -(coeff p (sa s q)).im ≤ (3/2:ℝ)* (-(coeff p (sa 0 q)).im) := by
  have sr:=sin_range h
  have cp:=Real.cos_pos_of_mem_Ioo (angles h)
  have up:0<b p-Real.sin q:=by linarith
  have lo:0<a p+Real.sin q:=by linarith
  have X:=single_slope_cap (b p) s q (abs_b_le p) (abs_pos.mpr up.ne')
  have Y:=single_slope_cap (-a p) s q (by simpa using abs_a_le p)
    (abs_pos.mpr (by linarith : -a p-Real.sin q≠0))
  rw [abs_of_pos up,abs_of_pos cp] at X
  rw [abs_of_neg (show -a p-Real.sin q<0 by linarith),abs_of_pos cp] at Y
  rw [show -(-a p-Real.sin q)=a p+Real.sin q by ring] at Y
  rw [diagonal_dissipation h,coeff,Complex.sub_im]
  have h1:= (neg_abs_le ((Complex.cosh (sa s q)/pole (b p) (sa s q)).im))
  have h2:= le_abs_self ((Complex.cosh (sa s q)/pole (-a p) (sa s q)).im)
  calc
    _≤3*Real.cos q/(2*(b p-Real.sin q))+3*Real.cos q/(2*(a p+Real.sin q)):=by linarith
    _=_:=by field_simp

#print axioms dissipation_cap
#print axioms single_slope_cap
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
