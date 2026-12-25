import AdS4CFT3.TwistedChamberOrbit
/-! # Microscopic kernels for the all-rank existence homotopy
The two real forces are extracted from the original principal Bethe logarithm,
not postulated. The real force is a hyperbolic log ratio. The phase force is
odd in the radial difference; its boundedness and angular admissibility use
the sharp, unwrapped phase theorem. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset Set Filter
open scoped Topology
def sa (s a:ℝ):ℂ:=(s:ℂ)-(a:ℂ)*I
def A (s a:ℝ):ℝ:=Real.log ((Real.cosh s+Real.sin a)/(Real.cosh s-Real.sin a))
def B (s a:ℝ):ℝ:= -(L (sa s a)).im-Real.pi
def angle (a:ℝ):Prop:=a∈Ioo (-(Real.pi/2)) (Real.pi/2)
theorem sa_strip {a:ℝ}(h:angle a)(s:ℝ):InStrip (sa s a):=by
  change _< (sa s a).im ∧ (sa s a).im<_
  simp only [sa,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_sub]
  exact ⟨by linarith [h.2],by linarith [h.1]⟩
theorem B_odd {a:ℝ}(h:angle a)(s:ℝ):B (-s) a= -B s a:=by
  have f:sa (-s) a=flip (sa s a):=by unfold sa flip bar;push_cast;rw [map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal];ring
  unfold B;rw [f,L_flip (sa_strip h s)];simp [bar,period,Complex.mul_im];ring
theorem B_bound {a:ℝ}(h:angle a)(s:ℝ):B s a∈Ioo (-Real.pi) Real.pi:=by
  have H:=sharp_phase (sa_strip h s);unfold B;exact ⟨by linarith [H.2],by linarith [H.1]⟩
private theorem radii (s a:ℝ):
    Complex.normSq (1-I*Complex.exp (sa s a))=2*Real.exp s*(Real.cosh s-Real.sin a) ∧
    Complex.normSq (1+I*Complex.exp (sa s a))=2*Real.exp s*(Real.cosh s+Real.sin a):=by
  have rei:(sa s a).re=s:=by simp [sa,Complex.mul_re]
  have imi:(sa s a).im= -a:=by simp [sa,Complex.mul_im]
  have tr:=Real.sin_sq_add_cos_sq a
  have exp:Real.exp s*Real.exp (-s)=1:=by rw [←Real.exp_add];simp
  constructor <;>simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,sub_zero,zero_add,zero_sub,Complex.exp_re,Complex.exp_im,rei,imi,Real.cos_neg,Real.sin_neg,Real.cosh_eq] <;>
    linear_combination (Real.exp s)^2*tr - exp
theorem A_from_log {a:ℝ}(ha:angle a)(s:ℝ):A s a= -(L (sa s a)).re:=by
  let u:=1-I*Complex.exp (sa s a);let v:=1+I*Complex.exp (sa s a)
  obtain ⟨hu,hv⟩:=right_regular (inside (sa_strip ha s))
  have pu:‖u‖≠0:=norm_ne_zero_iff.mpr hu
  have pv:‖v‖≠0:=norm_ne_zero_iff.mpr hv
  have rat:‖v‖^2/‖u‖^2=(Real.cosh s+Real.sin a)/(Real.cosh s-Real.sin a):=by
    rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,(radii s a).1,(radii s a).2,mul_div_mul_left _ _ (by positivity)]
  unfold A;rw [←rat,Real.log_div (pow_ne_zero _ pv) (pow_ne_zero _ pu),Real.log_pow,Real.log_pow]
  have E:(L (sa s a)).re=2*(Real.log ‖u‖-Real.log ‖v‖):=by simp [L,Complex.mul_re,Complex.log_re,u,v]
  rw [E];push_cast;ring
theorem A_even (s a:ℝ):A (-s) a=A s a:=by rw [A,A,Real.cosh_neg]
theorem A_odd (s a:ℝ):A s (-a)= -A s a:=by rw [A,A,Real.sin_neg,←Real.log_inv,inv_div];congr 1 <;>ring
#print axioms A_from_log
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
