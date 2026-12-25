import AdS4CFT3.ThermalHairHomogeneousStaticSourceGibbsHessian

/-! # Exact thermodynamic signature under the physical state/source Legendre map

For the symmetric real physical Gibbs Hessian the negative quadratic
form criterion is precisely negative temperature pivot and positive
determinant. The negative-scaled inverse identities and nonzero
normalization imply that this criterion holds iff the genuine state
Hessian is positive definite. This is the ordinary equilibrium
thermodynamic signature test; neither implication asserts an
all-mode dynamical stability theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous

namespace RealStaticStateResponse
variable (M:RealStaticStateResponse)

theorem gibbs_negative_form_iff (sym:M.gibbsTj=M.gibbsjT):
    (∀t j:ℝ,t≠0∨j≠0→M.gibbsQuadratic t j<0)↔
      M.gibbsTT<0∧0<M.gibbsDet:=by
  constructor
  · intro H
    have n:M.gibbsTT<0:=by simpa [gibbsQuadratic] using H 1 0 (Or.inl one_ne_zero)
    have Q:=H (-M.gibbsTj/M.gibbsTT) 1 (Or.inr one_ne_zero)
    rw [M.gibbs_quadratic_completed_square sym n.ne] at Q
    have Z:M.gibbsDet/M.gibbsTT<0:=by
      simpa [neg_div] using Q
    have E:0<M.gibbsDet:=by
      have z:0*M.gibbsTT<M.gibbsDet:=(div_lt_iff_of_neg n).mp Z
      simpa only [zero_mul] using z
    exact ⟨n,E⟩
  · rintro ⟨n,D⟩ t j N
    rw [M.gibbs_quadratic_completed_square sym n.ne]
    have d:M.gibbsDet/M.gibbsTT<0:=div_neg_of_pos_of_neg D n
    by_cases e:j=0
    · subst j
      have tn:t≠0:=N.resolve_right (fun x=>x rfl)
      simp only [mul_zero,add_zero,zero_pow (by norm_num:2≠0)]
      exact mul_neg_of_neg_of_pos n (sq_pos_of_ne_zero tn)
    · have A:M.gibbsTT*(t+M.gibbsTj/M.gibbsTT*j)^2≤0:=
        mul_nonpos_of_nonpos_of_nonneg n.le (sq_nonneg _)
      have B:M.gibbsDet/M.gibbsTT*j^2<0:=mul_neg_of_neg_of_pos d (sq_pos_of_ne_zero e)
      linarith

theorem gibbs_state_opposite_definiteness (sn:M.σ≠0) (nn:M.N≠0)
    (an:M.αa≠0) (dn:M.det≠0)
    (R:M.σ*M.ta=M.N*(M.αa*M.jJ-M.αJ*M.ja)):
    (∀t j:ℝ,t≠0∨j≠0→M.gibbsQuadratic t j<0)↔
      (∀S α:ℝ,S≠0∨α≠0→0<M.quadratic S α):=by
  rw [M.gibbs_negative_form_iff (M.gibbs_hessian_symmetric R),
    M.positive_quadratic_iff (M.state_hessian_symmetric sn an R)]
  change (M.gibbsTT<0∧0<M.gibbsDet)↔(0<M.hαα∧0<M.stateDet)
  have H:=M.gibbs_state_determinants sn an dn
  have np:0<M.N^2:=sq_pos_of_ne_zero nn
  have detP:0<M.gibbsDet↔0<M.stateDet:=by
    constructor
    · intro g
      by_contra h
      have E:=mul_nonpos_of_nonneg_of_nonpos g.le (le_of_not_gt h)
      linarith
    · intro s
      by_contra h
      have E:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) s.le
      linarith
  have e: M.gibbsTT= -M.hαα/M.stateDet:=(M.gibbs_inverse_state_readouts sn nn an dn R).1
  constructor
  · rintro ⟨gt,gd⟩
    have sd:=detP.mp gd
    rw [e] at gt
    have A:(-M.hαα)<0:=by simpa only [zero_mul] using (div_lt_iff₀ sd).mp gt
    exact ⟨neg_neg_iff_pos.mp A,sd⟩
  · rintro ⟨p,sd⟩
    exact ⟨e.symm ▸ div_neg_of_neg_of_pos (neg_neg_of_pos p) sd,detP.mpr sd⟩

end RealStaticStateResponse

#print axioms RealStaticStateResponse.gibbs_state_opposite_definiteness
end AdS4CFT3.Scalar.Thermal.Homogeneous
