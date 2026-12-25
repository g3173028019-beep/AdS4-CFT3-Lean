import AdS4CFT3.DiskQESAngularOnShellEntropyStability
import AdS4CFT3.DiskQESAngularWeakStateBulkEntropy

/-!
# Actual bounded state Taylor entropy Lipschitz controls
The entropy is evaluated on genuine reconstructed measured
L² heights. Bounded affine, Hessian and third-force data
give quantitative Lipschitz estimates in shape and in the
state operator inputs. No symmetry is needed merely for
the bounds; symmetry remains a premise of the stationary
on-shell Taylor derivation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem real_inner_of_force_norm_bound (F z : DiskGradientL2):
    |inner ℝ F z|≤‖F‖*‖z‖:=by
  have A:=norm_inner_le_norm (𝕜:=ℝ) F z
  simpa only [Real.norm_eq_abs] using A

theorem bounded_state_hessian_form_shape_lipschitz (K : DiskStateHessian) (x y : DiskGradientL2):
    |inner ℝ (K x) x-inner ℝ (K y) y|≤‖K‖*(‖x‖+‖y‖)*‖x-y‖ := by
  have E:inner ℝ (K x) x-inner ℝ (K y) y=
      inner ℝ (K (x-y)) x+inner ℝ (K y) (x-y):=by
    rw [map_sub,inner_sub_left,inner_sub_right]
    ring
  rw [E]
  have A:|inner ℝ (K (x-y)) x|≤‖K‖*‖x-y‖*‖x‖:=
    (real_inner_of_force_norm_bound _ _).trans (mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _))
  have B:|inner ℝ (K y) (x-y)|≤‖K‖*‖y‖*‖x-y‖:=
    (real_inner_of_force_norm_bound _ _).trans (mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _))
  exact (abs_add_le _ _).trans ((add_le_add A B).trans_eq (by ring))

theorem bounded_state_third_form_shape_lipschitz (T : DiskStateThirdForce) (x y : DiskGradientL2):
    |inner ℝ (T x x) x-inner ℝ (T y y) y|≤
      ‖T‖*(‖x‖^2+‖y‖*‖x‖+‖y‖^2)*‖x-y‖ := by
  have E:inner ℝ (T x x) x-inner ℝ (T y y) y=
      inner ℝ (T (x-y) x) x+inner ℝ (T y (x-y)) x+inner ℝ (T y y) (x-y):=by
    rw [map_sub]
    change _=inner ℝ (T x x-T y x) x+inner ℝ (T y (x-y)) x+inner ℝ (T y y) (x-y)
    rw [map_sub,inner_sub_left,inner_sub_left,inner_sub_right]
    ring
  rw [E]
  have B:∀u v w : DiskGradientL2,|inner ℝ (T u v) w|≤‖T‖*‖u‖*‖v‖*‖w‖:=by
    intro u v w
    calc
      _≤‖T u v‖*‖w‖:=real_inner_of_force_norm_bound _ _
      _≤‖T u‖*‖v‖*‖w‖:=mul_le_mul_of_nonneg_right ((T u).le_opNorm v) (norm_nonneg _)
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg _)) (norm_nonneg _)
  have C:|inner ℝ (T (x-y) x) x+inner ℝ (T y (x-y)) x+inner ℝ (T y y) (x-y)|≤
    |inner ℝ (T (x-y) x) x|+|inner ℝ (T y (x-y)) x|+|inner ℝ (T y y) (x-y)|:=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  exact C.trans ((add_le_add (add_le_add (B (x-y) x x) (B y (x-y) x)) (B y y (x-y))).trans_eq (by ring))

def boundedStateShapeLipschitzConstant (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce)
    (x y : DiskGradientL2):ℝ :=
  ‖F‖+‖K‖*(‖x‖+‖y‖)/2+‖T‖*(‖x‖^2+‖y‖*‖x‖+‖y‖^2)/6

theorem bounded_state_shape_lipschitz_constant_nonneg (F : DiskGradientL2) (K : DiskStateHessian)
    (T : DiskStateThirdForce) (x y : DiskGradientL2):
    0≤boundedStateShapeLipschitzConstant F K T x y:=by
  unfold boundedStateShapeLipschitzConstant
  positivity

theorem bounded_state_taylor_shape_lipschitz (F : DiskGradientL2) (K : DiskStateHessian)
    (T : DiskStateThirdForce) (x y : DiskGradientL2):
    |boundedStateTaylorEntropy F K T x-boundedStateTaylorEntropy F K T y|≤
      boundedStateShapeLipschitzConstant F K T x y*‖x-y‖ := by
  have E:boundedStateTaylorEntropy F K T x-boundedStateTaylorEntropy F K T y=
    inner ℝ F (x-y)+(inner ℝ (K x) x-inner ℝ (K y) y)/2+
      (inner ℝ (T x x) x-inner ℝ (T y y) y)/6:=by
    unfold boundedStateTaylorEntropy
    rw [inner_sub_right]
    ring
  rw [E]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤6)]
  have H:=div_le_div_of_nonneg_right (bounded_state_hessian_form_shape_lipschitz K x y) (by norm_num : (0:ℝ)≤2)
  have J:=div_le_div_of_nonneg_right (bounded_state_third_form_shape_lipschitz T x y) (by norm_num : (0:ℝ)≤6)
  exact (add_le_add (add_le_add (real_inner_of_force_norm_bound _ _) H) J).trans_eq (by unfold boundedStateShapeLipschitzConstant;ring)

theorem bounded_state_taylor_input_lipschitz (F G : DiskGradientL2) (K L : DiskStateHessian)
    (T U : DiskStateThirdForce) (x : DiskGradientL2):
    |boundedStateTaylorEntropy F K T x-boundedStateTaylorEntropy G L U x|≤
      ‖F-G‖*‖x‖+‖K-L‖*‖x‖^2/2+‖T-U‖*‖x‖^3/6 := by
  have E:boundedStateTaylorEntropy F K T x-boundedStateTaylorEntropy G L U x=
      inner ℝ (F-G) x+(inner ℝ ((K-L) x) x)/2+(inner ℝ (T x x) x-inner ℝ (U x x) x)/6:=by
    unfold boundedStateTaylorEntropy
    change _=inner ℝ (F-G) x+(inner ℝ (K x-L x) x)/2+(inner ℝ (T x x) x-inner ℝ (U x x) x)/6
    rw [inner_sub_left,inner_sub_left]
    ring
  rw [E]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤6)]
  have A:|inner ℝ ((K-L) x) x|≤‖K-L‖*‖x‖^2:=
    (real_inner_of_force_norm_bound _ _).trans ((mul_le_mul_of_nonneg_right ((K-L).le_opNorm x) (norm_nonneg _)).trans_eq (by ring))
  exact add_le_add (add_le_add (real_inner_of_force_norm_bound _ _) (div_le_div_of_nonneg_right A (by norm_num)))
    (div_le_div_of_nonneg_right (actual_state_cubic_term_stability T U) (by norm_num))

#print axioms bounded_state_taylor_shape_lipschitz
#print axioms bounded_state_taylor_input_lipschitz
end AdS4CFT3.DiskQES.Angular
