import AdS4CFT3.M2FIRankTwoFischerWard
/-! # The two diagonal Gaussian ladders of the deformed physical trace
For a (real or complex bilinear) slope slope, L=A₀₀+slope A₁₁ has adjoint
δ=∂₀₀+slope∂₁₁ in the unscaled Fischer readout. Its contraction is
1+slope². Proving the ladder once covers free translations (slope=1) and the
relative Cartan letter (slope=−1); the complicated FI weight belongs only
to the balanced off-diagonal pair. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwo
open Finset MvPolynomial M2FIRankTwoColorFlow
def linearMode (slope:ℂ):MatrixPoly:=X (false,false)+C slope*X (true,true)
def lowerMode (slope:ℂ)(Q:MatrixPoly):MatrixPoly:=pderiv (false,false) Q+slope • pderiv (true,true) Q

theorem fischer_bilinear_symmetry (ζ:ℝ)(P Q:MatrixPoly):polynomialDual ζ Q P=polynomialDual ζ P Q:=by
  induction P using MvPolynomial.induction_on' with
  | add P R h k=>rw [map_add,right_sum,h,k]
  | monomial e a=>
    induction Q using MvPolynomial.induction_on' with
    | add Q R h k=>rw [right_sum,map_add,h,k]
    | monomial f b=>
      rw [dual_monomial,dual_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
      by_cases same:e=f
      · subst f;simp <;>ring
      · simp [same,Ne.symm same]

theorem linear_mode_ward (ζ:ℝ)(slope:ℂ)(P Q:MatrixPoly):
    polynomialDual ζ Q (linearMode slope*P)=polynomialDual ζ (lowerMode slope Q) P:=by
  unfold linearMode lowerMode
  rw [add_mul,mul_assoc (C slope),C_mul',map_add,map_smul,diagonal_creation,diagonal_creation,right_sum,right_scalar]
  rfl

theorem lower_mode_leibniz (slope:ℂ)(P Q:MatrixPoly):
    lowerMode slope (P*Q)=lowerMode slope P*Q+P*lowerMode slope Q:=by
  simp only [lowerMode,pderiv_mul,Algebra.smul_def];ring

theorem lower_mode_power (slope:ℂ)(P:MatrixPoly)(s:ℕ):lowerMode slope (P^s)=s*P^(s-1)*lowerMode slope P:=by
  simp only [lowerMode,pderiv_pow,Algebra.smul_def];ring

theorem lower_mode_linear (slope μ:ℂ):lowerMode slope (linearMode μ)=C (1+slope*μ):=by
  simp only [lowerMode,linearMode,map_add,pderiv_C_mul,pderiv_X_self,
    pderiv_X_of_ne (show (true,true)≠(false,false) by decide),
    pderiv_X_of_ne (show (false,false)≠(true,true) by decide),mul_zero,add_zero,mul_one,zero_add,
    Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,map_one]

theorem lower_mode_descendant (slope:ℂ)(P:MatrixPoly)(p:lowerMode slope P=0)(s:ℕ):
    lowerMode slope ((linearMode slope)^(s+1)*P)=(((s:ℂ)+1)*(1+slope^2)) • ((linearMode slope)^s*P):=by
  rw [lower_mode_leibniz,lower_mode_power,lower_mode_linear,p,mul_zero,add_zero]
  simp [Algebra.smul_def,pow_two] <;>push_cast <;>ring

theorem annihilate_unmatched (ζ:ℝ)(slope:ℂ)(P Q:MatrixPoly)(p:lowerMode slope P=0)(r:ℕ):
    polynomialDual ζ P ((linearMode slope)^(r+1)*Q)=0:=by
  rw [pow_succ',mul_assoc,linear_mode_ward,p]
  have h:=right_scalar ζ ((linearMode slope)^r*Q) 0 0
  simpa using h

theorem remove_one_pair (ζ:ℝ)(slope:ℂ)(P Q:MatrixPoly)(q:lowerMode slope Q=0)(r t:ℕ):
    polynomialDual ζ ((linearMode slope)^(t+1)*Q) ((linearMode slope)^(r+1)*P)=
      (((t:ℂ)+1)*(1+slope^2))*polynomialDual ζ ((linearMode slope)^t*Q) ((linearMode slope)^r*P):=by
  calc
    _=polynomialDual ζ ((linearMode slope)^(t+1)*Q) (linearMode slope*((linearMode slope)^r*P)):=by rw [←mul_assoc,←pow_succ']
    _=_:=by rw [linear_mode_ward,lower_mode_descendant slope Q q t,right_scalar]

theorem unmatched_modes (ζ:ℝ)(slope:ℂ)(P Q:MatrixPoly)(p:lowerMode slope P=0)(q:lowerMode slope Q=0)
    (r t:ℕ)(ne:r≠t):polynomialDual ζ ((linearMode slope)^t*Q) ((linearMode slope)^r*P)=0:=by
  induction r generalizing t with
  | zero=>cases t with
    | zero=>exact False.elim (ne rfl)
    | succ t=>rw [pow_zero,one_mul,fischer_bilinear_symmetry];exact annihilate_unmatched ζ slope P Q p t
  | succ r ih=>cases t with
    | zero=>rw [pow_zero,one_mul];exact annihilate_unmatched ζ slope Q P q r
    | succ t=>rw [remove_one_pair ζ slope P Q q,ih t (fun h=>ne (congrArg Nat.succ h)),mul_zero]

theorem matched_modes (ζ:ℝ)(slope:ℂ)(P Q:MatrixPoly)(q:lowerMode slope Q=0)(r:ℕ):
    polynomialDual ζ ((linearMode slope)^r*Q) ((linearMode slope)^r*P)=
      ((1+slope^2)^r*(r.factorial:ℂ))*polynomialDual ζ Q P:=by
  induction r with
  | zero=>simp
  | succ r ih=>rw [remove_one_pair ζ slope P Q q,ih,pow_succ,Nat.factorial_succ];push_cast;ring

#print axioms unmatched_modes
#print axioms matched_modes
end AdS4CFT3.M2FIRankTwo
