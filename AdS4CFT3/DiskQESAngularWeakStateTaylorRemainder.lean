import AdS4CFT3.DiskQESAngularWeakStateBulkEntropy

/-!
# Explicit third-order Taylor remainder for genuine bounded bulk state variation

The supplied state entropy need not equal a cubic polynomial.
Assume only that its actual regularized height functional
has the indicated third-order Taylor expansion in the
true L² height norm. A finite-energy feedback shape has
height O(ε). Its Taylor remainder divided by ε³ therefore
tends to zero. The proof gives the actual real uniform
remainder estimate on this weak path; it does not assume
an unspecified state entropy is differentiable.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

def StateThirdTaylorRemainder (S : DiskGradientL2→ℝ)
    (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce) : Prop :=
  ∀δ>0,∃r>0,∀x:DiskGradientL2,‖x‖<r→
    |S x-S 0-boundedStateTaylorEntropy F K T x|≤δ*‖x‖^3

theorem weak_feedback_height_linear_bound (h k l : DiskGradientL2) {eps : ℝ}
    (E : 0≤eps) (U : eps≤1):
    ‖weakFeedbackHeight h k l eps‖≤eps*(‖h‖+‖k‖+‖l‖) := by
  unfold weakFeedbackHeight
  have A:‖eps • h+eps^2 • k+eps^3 • l‖≤‖eps • h‖+‖eps^2 • k‖+‖eps^3 • l‖:=
    (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg E,
    Real.norm_of_nonneg (pow_nonneg E _),Real.norm_of_nonneg (pow_nonneg E _)] at A
  have E2:eps^2≤eps:=by nlinarith only [mul_nonneg E (sub_nonneg.mpr U)]
  have E3:eps^3≤eps:=by nlinarith only [mul_nonneg E (sub_nonneg.mpr E2),E2]
  nlinarith only [A,mul_le_mul_of_nonneg_right E2 (norm_nonneg k),mul_le_mul_of_nonneg_right E3 (norm_nonneg l)]

theorem weak_feedback_actual_state_remainder_limit {S : DiskGradientL2→ℝ}
    {F : DiskGradientL2} {K : DiskStateHessian} {T : DiskStateThirdForce}
    (R : StateThirdTaylorRemainder S F K T) (h k l : DiskGradientL2):
    Tendsto (fun eps:ℝ=>(S (weakFeedbackHeight h k l eps)-S 0-
      boundedStateTaylorEntropy F K T (weakFeedbackHeight h k l eps))/eps^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ D
  let C:=‖h‖+‖k‖+‖l‖+1
  have C0:0<C:=by unfold C;positivity
  let z:=δ/(2*C^3)
  have Z:0<z:=div_pos D (mul_pos (by norm_num) (pow_pos C0 _))
  obtain ⟨r,R0,B⟩:=R z Z
  have M:0<min 1 (r/C):=lt_min one_pos (div_pos R0 C0)
  filter_upwards [Ioo_mem_nhdsGT M] with eps E
  have U:eps<1:=E.2.trans_le (min_le_left _ _)
  have W:eps<r/C:=E.2.trans_le (min_le_right _ _)
  let x:=weakFeedbackHeight h k l eps
  have L:‖x‖≤eps*C:=(weak_feedback_height_linear_bound h k l E.1.le U.le).trans
    (mul_le_mul_of_nonneg_left (by unfold C;linarith) E.1.le)
  have L0:‖x‖<r:=L.trans_lt ((lt_div_iff₀ C0).mp W)
  have A:=B x L0
  have V:‖x‖^3≤(eps*C)^3:=pow_le_pow_left₀ (norm_nonneg _) L 3
  have K0:|S x-S 0-boundedStateTaylorEntropy F K T x|≤δ/2*eps^3:=by
    calc
      _≤z*‖x‖^3:=A
      _≤z*(eps*C)^3:=mul_le_mul_of_nonneg_left V Z.le
      _=_:=by unfold z;field_simp [C0.ne'] <;>ring
  change dist ((S x-S 0-boundedStateTaylorEntropy F K T x)/eps^3) 0<δ
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (pow_pos E.1 _)]
  apply (div_lt_iff₀ (pow_pos E.1 _)).mpr
  exact K0.trans_lt (mul_lt_mul_of_pos_right (by linarith only [D]) (pow_pos E.1 _))

#print axioms weak_feedback_actual_state_remainder_limit
end AdS4CFT3.DiskQES.Angular
