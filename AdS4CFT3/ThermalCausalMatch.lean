import AdS4CFT3.ThermalCausalTransform
import AdS4CFT3.ThermalQuasinormal

/-! Full complex response, from independent boundary and bulk equations.
The directly integrable alternate branch fixes the real part as well as the
imaginary part without an undetermined local subtraction. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- d=3/2+s. This signed-branch action normalization is positive in both
unitary branches; on the alternate branch Γ(s)<0 and s<0. -/
def signedPositionNorm (s:ℝ):ℝ:=2*s*Real.Gamma (3/2+s)/(Real.pi^(3/2:ℝ)*Real.Gamma s)
lemma alt_gamma_neg {s:ℝ}(h:-1<s)(h':s<0):Real.Gamma s<0:=by
  have P:=Real.Gamma_pos_of_pos (show 0<s+1 by linarith);rw[Real.Gamma_add_one h'.ne] at P
  exact neg_of_mul_pos_left (mul_comm s _ ▸ P) h'.le
lemma alternate_norm_pos {s:ℝ}(h:-1<s)(h':s<0):0<signedPositionNorm s:=by
  have N:=alt_gamma_neg h h';have G:=Real.Gamma_pos_of_pos (show 0<3/2+s by linarith)
  unfold signedPositionNorm;exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h') G) (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos Real.pi_pos _) N)

lemma causal_norm {s:ℝ}(h:-1<s)(h':s< -(1/2)):
    signedPositionNorm s*(Real.sin (Real.pi*(3/2+s))*coneBeta (3/2+s))*Real.Gamma (-s)^2=
    2*s*(Real.Gamma (-s)/Real.Gamma s):=by
  let d:=3/2+s;have D:0<d:=by unfold d;linarith
  have d1:d<1:=by unfold d;linarith
  have S:0<Real.sin (Real.pi*d):=Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos D) (mul_lt_of_lt_one_right Real.pi_pos d1)
  have G:=Real.Gamma_pos_of_pos D;have GN:=alt_gamma_neg h (by linarith:s<0);have GP:=Real.Gamma_pos_of_pos (show 0< -s by linarith)
  have R:=Real.Gamma_mul_Gamma_one_sub d
  have Z:Real.sin (Real.pi*d)*Real.Gamma (1-d)=Real.pi/Real.Gamma d:=by
    apply (eq_div_iff G.ne').mpr;have T:Real.Gamma d*Real.Gamma (1-d)*Real.sin (Real.pi*d)=Real.pi:=(eq_div_iff S.ne').mp R;linear_combination T
  have P:Real.pi^(3/2:ℝ)=Real.pi*Real.sqrt Real.pi:=by rw[Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add Real.pi_pos,Real.rpow_one]
  have E:(1/2:ℝ)+(1-d)= -s:=by unfold d;ring
  change (2*s*Real.Gamma d/(Real.pi^(3/2:ℝ)*Real.Gamma s))*(Real.sin (Real.pi*d)*coneBeta d)*Real.Gamma (-s)^2=_
  unfold coneBeta AdS4CFT3.AdSContactThree.beta;rw[E,Real.Gamma_one_half_eq,P]
  field_simp [Real.pi_ne_zero,(Real.sqrt_pos.mpr Real.pi_pos).ne',GN.ne,GP.ne',G.ne'] at Z ⊢
  linear_combination s*Z

lemma ret_arg_bulk (s xi:ℝ)(ω:ℂ):
    retArg (1+s) (retKp xi ω)=bMode s xi ω+(s:ℂ) ∧ retArg (1+s) (retKm xi ω)=aMode s xi ω+(s:ℂ):=by
  unfold retArg retKp retKm aMode bMode gaussA gaussB betaMinus horizonExp;push_cast;constructor <;> ring

/-- Equality of the *whole* complex response against the actual retarded
cone integral at every frequency Im ω≥0; it is not only a spectral match. -/
theorem causal_holographic_match {s:ℝ}{ω:ℂ}(h:-1<s)(h':s< -(1/2))(hω:0≤ω.im)(xi:ℝ):
    (signedPositionNorm s:ℂ)*retardedChart (3/2+s) xi ω=(2*(s:ℂ))*green s xi ω:=by
  rw[causal_transform (by linarith:1/2<3/2+s) (by linarith) hω,show (3/2+s)-1/2=1+s by ring]
  obtain ⟨A,B⟩:=ret_arg_bulk s xi ω
  unfold retLineValue;rw[A,B,show 1-((1+s:ℝ):ℂ)=-(s:ℂ) by push_cast;ring];simp only[add_neg_cancel_right]
  have C:=congrArg Complex.ofReal (causal_norm h h')
  unfold green
  simp only[Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,←Complex.Gamma_ofReal,Complex.ofReal_neg,div_eq_mul_inv,mul_inv] at C ⊢
  linear_combination (Complex.Gamma (aMode s xi ω+↑s)*Complex.Gamma (bMode s xi ω+↑s)/(Complex.Gamma (aMode s xi ω)*Complex.Gamma (bMode s xi ω)))*C

#print axioms causal_holographic_match
end
end AdS4CFT3.Scalar.Thermal
