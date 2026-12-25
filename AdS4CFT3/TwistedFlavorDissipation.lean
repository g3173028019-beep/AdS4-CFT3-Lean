import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
/-! # Dissipation past the individual cosine sign changes
The two rational terms in the differentiated four-flavor Bethe kernel need
not have the same sign when an individual physical chemical potential exceeds π.
After clearing both positive pole norms their *sum* factors into a positive
interval product and an explicitly nonnegative (cosh s−1) remainder. -/
noncomputable section
namespace AdS4CFT3.TwistedFlavorDissipation
def den (c C u:ℝ):ℝ:=C^2-1+u^2-2*C*u*c+c^2
def cubic (a b C u:ℝ):ℝ:=C*(C^2-1-u^2+a*b)+(b-a)*u
theorem combined_identity (a b C u:ℝ):
    (C*b-u)*den (-a) C u+(C*a+u)*den b C u=(a+b)*cubic a b C u:=by unfold den cubic;ring
theorem cubic_remainder (a b C u:ℝ):
    cubic a b C u=(a+u)*(b-u)+(C-1)*(C^2+C-u^2+a*b):=by unfold cubic;ring
theorem cubic_positive {a b C u:ℝ}(ha:|a|≤1)(hb:|b|≤1)(hu:|u|≤1)(hC:1≤C)(hL: -a<u)(hU:u<b):
    0<cubic a b C u:=by
  have pr:|a*b|≤1:=by rw [abs_mul];simpa using mul_le_mul ha hb (abs_nonneg b) zero_le_one
  have ub:=abs_le.mp hu
  have sq:=mul_nonneg (show 0≤1-u by linarith [ub.2]) (show 0≤1+u by linarith [ub.1])
  have non:0≤C^2+C-u^2+a*b:=by nlinarith [(abs_le.mp pr).1,sq_nonneg (C-1)]
  rw [cubic_remainder];exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (mul_nonneg (sub_nonneg.mpr hC) non)
theorem combined_positive {a b C u V:ℝ}(ha:|a|≤1)(hb:|b|≤1)(hu:|u|≤1)(hC:1≤C)(hV:0<V)(hL: -a<u)(hU:u<b)
    (P:0<den b C u)(D:0<den (-a) C u):
    0< -(V*(u-C*b)/den b C u-V*(u-C*(-a))/den (-a) C u):=by
  have cr:=cubic_positive ha hb hu hC hL hU
  have prod:=mul_pos (show 0<a+b by linarith) cr
  rw [←combined_identity] at prod
  apply (mul_pos_iff_of_pos_right (mul_pos P D)).mp
  field_simp [P.ne',D.ne'];nlinarith [mul_pos hV prod]
#print axioms combined_positive
end AdS4CFT3.TwistedFlavorDissipation

