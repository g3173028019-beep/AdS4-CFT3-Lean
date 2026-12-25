import AdS4CFT3.ThermalHairHomogeneousStaticThermalStateHessian

/-!
# Exact two-state thermodynamic quadratic signature

The finite-hair independent static response yields a
symmetric real two-state quadratic form in (δS,δα)
whenever those physical state variables are a
nondegenerate coordinate system. Its full signature
is controlled by the same canonical determinant and
the fixed-entropy scalar slope. This module proves
the negative determinant saddle criterion, the
rank-one semidefinite degeneracy and the negative
definite case, including the zero scalar-pivot case.
These are statements about the static thermodynamic
quadratic form, not a dynamical mode count.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous

namespace RealStaticStateResponse
variable (M:RealStaticStateResponse)

def hDet:ℝ:=M.hSS*M.hαα-M.hSα*M.hαS

theorem quadratic_pivot_axis (a:ℝ):M.quadratic 0 a=M.hαα*a^2:=by
  simp [quadratic]

theorem quadratic_completed_axis (sym:M.hSα=M.hαS) (an:M.hαα≠0) (S:ℝ):
    M.quadratic S (-M.hSα/M.hαα*S)=M.hDet/M.hαα*S^2:=by
  rw [M.quadratic_completed_square sym an]
  unfold hDet
  have e:-M.hSα/M.hαα*S+M.hSα/M.hαα*S=0:=by ring
  simp [e]

theorem negative_det_indefinite (sym:M.hSα=M.hαS) (hn:M.hDet<0):
    (∃S α:ℝ,0<M.quadratic S α)∧(∃S α:ℝ,M.quadratic S α<0):=by
  rcases lt_trichotomy M.hαα 0 with ha|ha|ha
  · have ne:M.hαα≠0:=ha.ne
    refine ⟨⟨1,-M.hSα/M.hαα,?_⟩,⟨0,1,?_⟩⟩
    · have E:=M.quadratic_completed_axis sym ne 1
      simp only [mul_one,one_pow] at E
      rw [E]
      exact div_pos_of_neg_of_neg hn ha
    · simpa only [quadratic_pivot_axis,one_pow,mul_one] using ha
  · have hs:M.hSα≠0:=by
      intro h
      simpa [hDet,ha,h] using hn
    let αp:ℝ:=(1-M.hSS)/(2*M.hSα)
    let αn:ℝ:=(-1-M.hSS)/(2*M.hSα)
    have ep:M.quadratic 1 αp=1:=by
      unfold quadratic αp
      rw [←sym,ha]
      field_simp [hs] <;> ring
    have en:M.quadratic 1 αn= -1:=by
      unfold quadratic αn
      rw [←sym,ha]
      field_simp [hs] <;> ring
    exact ⟨⟨1,αp,by rw [ep];norm_num⟩,⟨1,αn,by rw [en];norm_num⟩⟩
  · have ne:M.hαα≠0:=ha.ne'
    refine ⟨⟨0,1,?_⟩,⟨1,-M.hSα/M.hαα,?_⟩⟩
    · simpa only [quadratic_pivot_axis,one_pow,mul_one] using ha
    · have E:=M.quadratic_completed_axis sym ne 1
      simp only [mul_one,one_pow] at E
      rw [E]
      exact div_neg_of_neg_of_pos hn ha

theorem positive_pivot_zero_det_semidefinite
    (sym:M.hSα=M.hαS) (hp:0<M.hαα) (zero:M.hDet=0):
    (∀S α:ℝ,0≤M.quadratic S α)∧
      ∀S α:ℝ,M.quadratic S α=0↔α= -M.hSα/M.hαα*S:=by
  have E(S α:ℝ):M.quadratic S α=M.hαα*(α+M.hSα/M.hαα*S)^2:=by
    rw [M.quadratic_completed_square sym hp.ne']
    change _+M.hDet/M.hαα*S^2=_
    rw [zero,zero_div,zero_mul,add_zero]
  constructor
  · intro S α
    rw [E]
    exact mul_nonneg hp.le (sq_nonneg _)
  · intro S α
    rw [E]
    constructor
    · intro z
      have q: (α+M.hSα/M.hαα*S)^2=0:=(mul_eq_zero.mp z).resolve_left hp.ne'
      have q0:α+M.hSα/M.hαα*S=0:=by
        by_contra n
        exact pow_ne_zero 2 n q
      linear_combination q0
    · intro h
      rw [h]
      have e:-M.hSα/M.hαα*S+M.hSα/M.hαα*S=0:=by ring
      simp [e]

theorem negative_pivot_positive_det_negative_definite
    (sym:M.hSα=M.hαS) (hp:M.hαα<0) (hd:0<M.hDet):
    ∀S α:ℝ,S≠0∨α≠0→M.quadratic S α<0:=by
  intro S α nz
  rw [M.quadratic_completed_square sym hp.ne]
  change _+M.hDet/M.hαα*S^2<0
  by_cases h:S=0
  · have an:α≠0:=nz.resolve_left (by simp [h])
    simpa [h] using mul_neg_of_neg_of_pos hp (sq_pos_of_ne_zero an)
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hp.le (sq_nonneg _))
      (mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hd hp) (sq_pos_of_ne_zero h))

end RealStaticStateResponse

#print axioms RealStaticStateResponse.negative_det_indefinite
#print axioms RealStaticStateResponse.positive_pivot_zero_det_semidefinite
#print axioms RealStaticStateResponse.negative_pivot_positive_det_negative_definite
end AdS4CFT3.Scalar.Thermal.Homogeneous
