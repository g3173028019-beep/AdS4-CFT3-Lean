import AdS4CFT3.TwistedJacobianAsymptotic
import AdS4CFT3.TwistedBadRowDensity
import Mathlib.Data.Fin.Rev
/-! # Ordinary versus logarithmic Bethe Jacobian, even away from a root
The finite magnetic handle-gluing formula uses derivatives of the actual
multiplicative Bethe equations. Each row carries an extra multiplier off
shell. On the *regular symmetric trial* opposite rows have reciprocal
multipliers, so their total absolute product is exactly one. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset Filter RadialBethe
open scoped Topology Matrix
def mirror (N:ℕ):Cartan N≃Cartan N:=Equiv.sumCongr Fin.revPerm Fin.revPerm
theorem mirrorX (s:Bool)(N:ℕ)(i:Fin N):openX s N i.rev=(openX s N i)⁻¹:=by
  have Q:openQuantile N i.rev=1-openQuantile N i:=by
    rw [show (i.rev:ℕ)=N-1-(i:ℕ) by rw [Fin.val_rev];omega];exact open_reflection i.isLt
  have h:trialU s (N+1) ((i.rev:ℕ)+1)+trialU s (N+1) ((i:ℕ)+1)=2*(Real.pi:ℂ):=by
    cases s <;>apply Complex.ext <;>simp only [trialU,holonomy,cartanPhase,ite_false,ite_true,Bool.false_eq_true,
      symV,symU,symX,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,sub_zero,add_zero] <;>
      change _=_ <;>try {change origin (N+1) ((i.rev:ℕ)+1)=_ at Q} <;>simp only [openQuantile] at Q <;>rw [Q] <;>ring
  have hn:openX s N i≠0:=open_nonzero _ _ _
  apply (mul_eq_one_iff_eq_inv₀ hn).mp
  unfold openX trialX;rw [←Complex.exp_add,←mul_add,h,show I*(2*(Real.pi:ℂ))=2*Real.pi*I by ring,Complex.exp_two_pi_mul_I]
theorem hyper_reciprocal {z:ℂ}(hz:z≠0):FiniteBethe.hyper z⁻¹=(FiniteBethe.hyper z)⁻¹:=by
  unfold FiniteBethe.hyper
  rw [show 1-I*z⁻¹=(z-I)/z by field_simp,show 1+I*z⁻¹=(z+I)/z by field_simp,div_pow,div_pow,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hz)]
  have A:z-I=(1+I*z)*(-I):=by linear_combination z*Complex.I_sq
  have B:z+I=(1-I*z)*I:=by linear_combination z*Complex.I_sq
  rw [A,B,mul_pow,mul_pow,neg_sq,mul_div_mul_right _ _ (pow_ne_zero 2 Complex.I_ne_zero),inv_div]
private theorem ratio_rev {N:ℕ}(i j:Fin N):openX false N j.rev/openX true N i.rev=(openX false N j/openX true N i)⁻¹:=by
  rw [mirrorX,mirrorX,inv_div,inv_div_inv]
private theorem multiplied_rev {N:ℕ}(k:ℕ)(u:Cartan N):
    multiplicative k (trialPoint N) (mirror N u)=(multiplicative k (trialPoint N) u)⁻¹:=by
  have d (i j:Fin N):FiniteBethe.hyper (openX false N j.rev/openX true N i.rev)=
      (FiniteBethe.hyper (openX false N j/openX true N i))⁻¹:=by
    rw [ratio_rev,hyper_reciprocal (div_ne_zero (open_nonzero false N j) (open_nonzero true N i))]
  cases u with
  | inl i=>
    change openX true N i.rev^k*(∏j:Fin N,FiniteBethe.hyper (openX false N j/openX true N i.rev))=(_*_)⁻¹
    rw [←Equiv.prod_comp Fin.revPerm (fun j:Fin N=>FiniteBethe.hyper (openX false N j/openX true N i.rev))]
    change openX true N i.rev^k*(∏j:Fin N,FiniteBethe.hyper (openX false N j.rev/openX true N i.rev))=(_*_)⁻¹
    simp_rw [d];rw [mirrorX,inv_pow,Finset.prod_inv_distrib,mul_inv];rfl
  | inr j=>
    change openX false N j.rev^k*(∏i:Fin N,FiniteBethe.hyper (openX false N j.rev/openX true N i))=(_*_)⁻¹
    rw [←Equiv.prod_comp Fin.revPerm (fun i:Fin N=>FiniteBethe.hyper (openX false N j.rev/openX true N i))]
    change openX false N j.rev^k*(∏i:Fin N,FiniteBethe.hyper (openX false N j.rev/openX true N i.rev))=(_*_)⁻¹
    simp_rw [d];rw [mirrorX,inv_pow,Finset.prod_inv_distrib,mul_inv];rfl
theorem trial_multiplier_ne_zero {N:ℕ}(k:ℕ)(u:Cartan N):multiplicative k (trialPoint N) u≠0:=by
  have E (i j:Fin N):FiniteBethe.hyper (openX false N j/openX true N i)≠0:=by
    obtain ⟨h1,h2⟩:=open_pole_free true i.isLt j.isLt
    exact div_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)
  cases u with
  | inl i=>exact mul_ne_zero (pow_ne_zero k (open_nonzero true N i)) (Finset.prod_ne_zero_iff.mpr fun j _=>E i j)
  | inr j=>exact mul_ne_zero (pow_ne_zero k (open_nonzero false N j)) (Finset.prod_ne_zero_iff.mpr fun i _=>E i j)
theorem multiplier_unit_norm (N k:ℕ):(∏u,‖multiplicative k (trialPoint N) u‖)=1:=by
  let P:=∏u,‖multiplicative k (trialPoint N) u‖
  have e:P=P⁻¹:=by
    change (∏u,‖multiplicative k (trialPoint N) u‖)=_
    rw [←Equiv.prod_comp (mirror N) (fun u=>‖multiplicative k (trialPoint N) u‖)]
    simp_rw [multiplied_rev,norm_inv];exact Finset.prod_inv_distrib ..
  have hp:0<P:=Finset.prod_pos fun u _=>norm_pos_iff.mpr (trial_multiplier_ne_zero k u)
  change P=1;have h:=(mul_eq_one_iff_eq_inv₀ hp.ne').mpr e;nlinarith
def ordinaryJ (N k:ℕ):Matrix (Cartan N) (Cartan N) ℂ:=
  Matrix.diagonal (multiplicative k (trialPoint N))*jMatrix k (G (trialPoint N))
theorem physical_det_norm (N k:ℕ):‖(ordinaryJ N k).det‖=‖(jMatrix k (G (trialPoint N))).det‖:=by
  unfold ordinaryJ;rw [Matrix.det_mul,Matrix.det_diagonal,norm_mul,norm_prod,multiplier_unit_norm,one_mul]
theorem ordinary_det_negligible:Tendsto (fun N:ℕ=>Real.log ‖(ordinaryJ N 1).det‖/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  apply determinant_negligible.congr;intro N;rw [physical_det_norm,Nat.cast_one];rfl
#print axioms physical_det_norm
#print axioms ordinary_det_negligible
end AdS4CFT3.Twisted.AlgebraicBethe
