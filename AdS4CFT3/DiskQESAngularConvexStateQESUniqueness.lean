import AdS4CFT3.DiskQESAngularExactMonotoneStateQESUniqueness
import Mathlib.Analysis.Convex.Deriv

/-!
# Convex actual state entropy implies exact weak QES uniqueness
An explicitly supplied convex physical state entropy with
its actual measured directional force has a monotone
force, by the genuine secant bound along every affine
height line. Combined with the actual strict nonlinear
area monotonicity, the exact projected weak QES has at
most one solution for ε>0. This is conditional on convex
state entropy, not a claim that arbitrary QFT states
satisfy such convexity or that a solution exists.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

theorem actual_convex_state_directional_support (S : DiskGradientL2→ℝ)
    (C : ConvexOn ℝ univ S) (F : DiskGradientL2→DiskGradientL2)
    (D : ∀x,StateDirectionalForceAt S x (F x)) (x y : DiskGradientL2):
    inner ℝ (F x) (y-x)≤S y-S x := by
  let l:ℝ →ᵃ[ℝ] DiskGradientL2:=AffineMap.lineMap x y
  have E:∀s:ℝ,l s=x+s • (y-x):=by
    intro s
    unfold l
    rw [AffineMap.lineMap_apply_module']
    abel
  have A:ConvexOn ℝ univ (fun s:ℝ=>S (l s)):=by
    simpa only [Set.preimage_univ,Function.comp_def] using C.comp_affineMap l
  have V:HasDerivAt (fun s:ℝ=>S (l s)) (inner ℝ (F x) (y-x)) 0:=by
    simp_rw [E]
    exact D x (y-x)
  have H:=A.le_slope_of_hasDerivAt (mem_univ (0:ℝ)) (mem_univ (1:ℝ)) zero_lt_one V
  have E0:l 0=x:=by rw [E];simp
  have E1:l 1=y:=by rw [E];simp
  simpa only [slope_def_field,sub_zero,div_one,E0,E1] using H

theorem actual_convex_state_force_monotone (S : DiskGradientL2→ℝ)
    (C : ConvexOn ℝ univ S) (F : DiskGradientL2→DiskGradientL2)
    (D : ∀x,StateDirectionalForceAt S x (F x)):
    MonotonePhysicalStateForce F := by
  intro x y
  have A:=actual_convex_state_directional_support S C F D x y
  have B:=actual_convex_state_directional_support S C F D y x
  have E:inner ℝ (F x) (y-x)= -inner ℝ (F x) (x-y):=by
    rw [show y-x= -(x-y) by abel,inner_neg_right]
  rw [E] at A
  rw [inner_sub_left]
  linarith only [A,B]

theorem actual_convex_state_qes_unique {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (S : DiskGradientL2→ℝ) (C : ConvexOn ℝ univ S)
    (F : DiskGradientL2→DiskGradientL2) (D : ∀x,StateDirectionalForceAt S x (F x))
    {eps : ℝ} (E : 0<eps) (u v : periodicPhysicalClosure H P)
    (U : exactPeriodicQESResidual H P u (F (periodicHeightOperator H P u)) eps=0)
    (V : exactPeriodicQESResidual H P v (F (periodicHeightOperator H P v)) eps=0):
    u=v :=
  exact_monotone_state_qes_unique H P F (actual_convex_state_force_monotone S C F D) E u v U V

#print axioms actual_convex_state_qes_unique
end AdS4CFT3.DiskQES.Angular
