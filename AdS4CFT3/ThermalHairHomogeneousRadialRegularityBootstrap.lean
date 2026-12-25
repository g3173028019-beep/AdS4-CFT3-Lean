import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Local ordinary radial regularity from actual differential rows

A differentiable field whose derivative equals a continuous expression
is C¹ on the open radial exterior. If that expression is itself C¹,
the field is C². The statements only compare functions on the actual
exterior, so no regularity at the singular horizon or outside the
physical coordinate patch is added.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology ContDiff

theorem radial_C1_from_explicit_derivative {R:ℝ} {f g:ℝ→ℝ}
    (H:∀r>R,HasDerivAt f (g r) r)
    (G:ContinuousOn g (Ioi R)):
    ContDiffOn ℝ 1 f (Ioi R):=by
  have E:ContDiffOn ℝ 0 g (Ioi R):=contDiffOn_zero.mpr G
  rw [show (1:ℕ∞ω)=0+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r hr=>(H r hr).differentiableAt.differentiableWithinAt,by simp,?_⟩
  exact E.congr fun r hr=>(H r hr).deriv

theorem radial_C2_from_explicit_derivative {R:ℝ} {f g:ℝ→ℝ}
    (H:∀r>R,HasDerivAt f (g r) r)
    (G:ContDiffOn ℝ 1 g (Ioi R)):
    ContDiffOn ℝ 2 f (Ioi R):=by
  rw [show (2:ℕ∞ω)=1+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r hr=>(H r hr).differentiableAt.differentiableWithinAt,by simp,?_⟩
  exact G.congr fun r hr=>(H r hr).deriv

#print axioms radial_C1_from_explicit_derivative
#print axioms radial_C2_from_explicit_derivative
end AdS4CFT3.Scalar.Thermal.Homogeneous
