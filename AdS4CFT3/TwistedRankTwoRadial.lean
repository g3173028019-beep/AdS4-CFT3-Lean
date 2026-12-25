import AdS4CFT3.TwistedPairedJacobian
/-! # An exact interacting rank-two k=1 ABJM Bethe vacuum: scalar equation
Writing the mirror-symmetric first gauge tuple as (x,1/x) and the other as
its conjugate, we construct x=-r/p, p=((r²-i)/(r²+i))². A real polynomial
changes sign in [3,4]; throughout that interval all denominators used in the
reduction remain nonzero. There is no numerical root assumption. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.RankTwo
open Complex Finset Set
def A (r:ℝ):ℝ:=r^8-6*r^4+1
def B (r:ℝ):ℝ:=4*r^6-4*r^2
def eqn (r:ℝ):ℝ:=r*(A r-B r)^2-(A r+B r)^2
theorem root_interval:∃r∈Icc (3:ℝ) 4,eqn r=0:=by
  have c:Continuous eqn:=by unfold eqn A B;fun_prop
  exact intermediate_value_Icc (by norm_num:(3:ℝ)≤4) c.continuousOn
    (show (0:ℝ)∈Icc (eqn 3) (eqn 4) by norm_num [eqn,A,B])
theorem positive_ab {r:ℝ}(h:3≤r):0<B r ∧ 0<A r-B r:=by
  obtain ⟨u,hu,rfl⟩:=exists_nonneg_add_of_le h
  unfold A B;constructor <;>ring_nf <;>positivity
def p (r:ℝ):ℂ:=((r:ℂ)^2-I)^2/((r:ℂ)^2+I)^2
theorem plus_ne (r:ℝ):(r:ℂ)^2+I≠0:=by intro H;have e:=congrArg Complex.im H;simpa [←Complex.ofReal_pow] using e
theorem minus_ne (r:ℝ):(r:ℂ)^2-I≠0:=by intro H;have e:=congrArg Complex.im H;simpa [←Complex.ofReal_pow] using e
theorem p_nz (r:ℝ):p r≠0:=div_ne_zero (pow_ne_zero _ (minus_ne r)) (pow_ne_zero _ (plus_ne r))
theorem p_conj (r:ℝ):starRingEnd ℂ (p r)=(p r)⁻¹:=by
  simp only [p,map_div₀,map_pow,map_sub,map_add,Complex.conj_ofReal,Complex.conj_I,sub_neg_eq_add,←sub_eq_add_neg,inv_div]
theorem p_abs (r:ℝ):‖p r‖=1:=by
  have E:=congrArg norm (p_conj r);rw [Complex.norm_conj,norm_inv] at E
  have H:=(mul_eq_one_iff_eq_inv₀ (norm_ne_zero_iff.mpr (p_nz r))).mpr E
  nlinarith [norm_nonneg (p r)]
theorem p_scatter {r:ℝ}(hr:0<r):FiniteBethe.hyper (1/(r:ℂ)^2)=p r:=by
  have h:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  unfold FiniteBethe.hyper p
  rw [show 1-I*(1/(r:ℂ)^2)=((r:ℂ)^2-I)/(r:ℂ)^2 by field_simp [h],show 1+I*(1/(r:ℂ)^2)=((r:ℂ)^2+I)/(r:ℂ)^2 by field_simp [h],div_pow,div_pow,div_div_div_cancel_right₀ (pow_ne_zero _ (pow_ne_zero _ h))]
theorem p_sq (r:ℝ):(p r)^2=((A r:ℂ)-I*B r)/((A r:ℂ)+I*B r):=by
  have hplus:((r:ℂ)^2+I)^4=(A r:ℂ)+I*B r:=by
    apply Complex.ext <;>norm_num [A,B,pow_succ,Complex.mul_re,Complex.mul_im] <;>ring
  have hminus:=congrArg (starRingEnd ℂ) hplus
  simp only [map_pow,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,←sub_eq_add_neg] at hminus
  unfold p;rw [div_pow,←pow_mul,←pow_mul];norm_num only [Nat.reduceMul];rw [hplus,hminus]
theorem cayley_chiral {a b:ℝ}(ha:0<a)(hab:0<a+b):
    FiniteBethe.hyper (((a:ℂ)-I*b)/(a+I*b))= -( ((a-b)/(a+b):ℝ)^2:ℂ):=by
  have D:(a:ℂ)+I*b≠0:=by intro E;have g:=congrArg Complex.re E;simp [Complex.mul_re] at g;exact ha.ne' g
  have I1:(1+I:ℂ)≠0:=by intro e;have h:=congrArg Complex.re e;norm_num at h
  have A1:1-I*(((a:ℂ)-I*b)/(a+I*b))=((a-b:ℝ):ℂ)*(1-I)/(a+I*b):=by
    push_cast;field_simp [D];linear_combination (b:ℂ)*Complex.I_sq
  have B1:1+I*(((a:ℂ)-I*b)/(a+I*b))=((a+b:ℝ):ℂ)*(1+I)/(a+I*b):=by
    push_cast;field_simp [D];linear_combination -(b:ℂ)*Complex.I_sq
  have ie:(1-I)/(1+I)=-I:=by apply (div_eq_iff I1).mpr;linear_combination Complex.I_sq
  unfold FiniteBethe.hyper;rw [←div_pow,A1,B1,div_div_div_cancel_right₀ D,mul_div_mul_comm,ie,mul_pow,neg_sq,Complex.I_sq];push_cast;ring
theorem minus_phase_diag {r:ℝ}(hr:3≤r):FiniteBethe.hyper ((p r)^2)= -(((A r-B r)/(A r+B r):ℝ)^2:ℂ):=by
  have ⟨b,a⟩:=positive_ab hr;rw [p_sq,cayley_chiral (by linarith) (by linarith)]
theorem root_fixed {r:ℝ}(h:3≤r)(hz:eqn r=0):r*((A r-B r)/(A r+B r))^2=1:=by
  have ⟨b,a⟩:=positive_ab h;have d:A r+B r≠0:=by linarith
  unfold eqn at hz;field_simp [d];linarith
#print axioms root_interval
#print axioms minus_phase_diag
end AdS4CFT3.Twisted.AlgebraicBethe.RankTwo
