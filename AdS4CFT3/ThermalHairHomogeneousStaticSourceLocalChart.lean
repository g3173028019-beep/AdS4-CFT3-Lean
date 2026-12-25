import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-!
# Ordinary local nonlinear source-chart inverse at a nonsingular static determinant

For a genuine C¹ nonlinear two-control family whose
physical (T,j) derivative is the real static source
matrix, a nonzero determinant yields a local inverse
chart of nonlinear states. Its differential is exactly
the two-column static response inverse, not an
independently assumed susceptibility. This theorem
is deliberately conditional on the actual nonlinear
chart and its identified derivative; it does not
assert global existence or monotonicity of any
finite-hair branch.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def realThermalJacobian (ta tJ ja jJ:ℝ):
    (ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  (ta • ContinuousLinearMap.fst ℝ ℝ ℝ+tJ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ja • ContinuousLinearMap.fst ℝ ℝ ℝ+jJ • ContinuousLinearMap.snd ℝ ℝ ℝ)

def realThermalJacobianEquiv (ta tJ ja jJ:ℝ) (ne:ta*jJ-tJ*ja≠0):
    (ℝ×ℝ)≃L[ℝ](ℝ×ℝ) where
  toFun:=fun x=>(ta*x.1+tJ*x.2,ja*x.1+jJ*x.2)
  invFun:=fun y=>((jJ*y.1-tJ*y.2)/(ta*jJ-tJ*ja),(ta*y.2-ja*y.1)/(ta*jJ-tJ*ja))
  left_inv:=by
    intro x
    apply Prod.ext <;> dsimp <;> apply (div_eq_iff ne).mpr <;> ring
  right_inv:=by
    intro y
    apply Prod.ext
    · change ta*((jJ*y.1-tJ*y.2)/(ta*jJ-tJ*ja))+tJ*((ta*y.2-ja*y.1)/(ta*jJ-tJ*ja))=y.1
      rw [←mul_div_assoc,←mul_div_assoc,←add_div]
      apply (div_eq_iff ne).mpr
      ring
    · change ja*((jJ*y.1-tJ*y.2)/(ta*jJ-tJ*ja))+jJ*((ta*y.2-ja*y.1)/(ta*jJ-tJ*ja))=y.2
      rw [←mul_div_assoc,←mul_div_assoc,←add_div]
      apply (div_eq_iff ne).mpr
      ring
  map_add':=by
    intro x y
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul':=by
    intro c x
    apply Prod.ext
    · change ta*(c*x.1)+tJ*(c*x.2)=c*(ta*x.1+tJ*x.2)
      ring
    · change ja*(c*x.1)+jJ*(c*x.2)=c*(ja*x.1+jJ*x.2)
      ring
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

theorem realThermalJacobianEquiv_eq (ta tJ ja jJ:ℝ) (ne:ta*jJ-tJ*ja≠0):
    (realThermalJacobianEquiv ta tJ ja jJ ne:(ℝ×ℝ)→L[ℝ](ℝ×ℝ))=
      realThermalJacobian ta tJ ja jJ:=by
  apply ContinuousLinearMap.ext
  intro x
  rfl

@[simp] theorem realThermalJacobianEquiv_inverse_apply
    (ta tJ ja jJ:ℝ) (ne:ta*jJ-tJ*ja≠0) (y:ℝ×ℝ):
    (realThermalJacobianEquiv ta tJ ja jJ ne).symm y=
      ((jJ*y.1-tJ*y.2)/(ta*jJ-tJ*ja),(ta*y.2-ja*y.1)/(ta*jJ-tJ*ja)):=rfl

theorem actual_nonlinear_thermal_source_local_inverse
    {F:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ} {ta tJ ja jJ:ℝ} (ne:ta*jJ-tJ*ja≠0)
    (C:ContDiffAt ℝ 1 F x) (H:HasFDerivAt F (realThermalJacobian ta tJ ja jJ) x):
    ∃g:(ℝ×ℝ)→(ℝ×ℝ),g (F x)=x∧
      (∀ᶠ z in 𝓝 x,g (F z)=z)∧(∀ᶠ y in 𝓝 (F x),F (g y)=y)∧
      HasFDerivAt g ((realThermalJacobianEquiv ta tJ ja jJ ne).symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (F x):=by
  let L:=realThermalJacobianEquiv ta tJ ja jJ ne
  have E:HasStrictFDerivAt F (L:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) x:=by
    apply C.hasStrictFDerivAt _ (by norm_num)
    rw [realThermalJacobianEquiv_eq]
    exact H
  exact ⟨E.localInverse F L x,E.localInverse_apply_image,E.eventually_left_inverse,E.eventually_right_inverse,
    E.to_localInverse.hasFDerivAt⟩

#print axioms realThermalJacobianEquiv
#print axioms actual_nonlinear_thermal_source_local_inverse
end AdS4CFT3.Scalar.Thermal.Homogeneous
