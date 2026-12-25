import AdS4CFT3.DiskQESAngularExactAreaSupportingInequality
import AdS4CFT3.DiskQESAngularConvexStateQESUniqueness

/-!
# Exact residual zero implies global weak minimum under convex state input
For a supplied actual convex state entropy with its genuine
measured directional force, the exact physical area and
the state entropy both satisfy actual supporting
inequalities. At an exact weak QES residual zero and
ε>0 their directional linear terms cancel for any
actual complete periodic competitor. Thus an existing
exact solution is a global minimizer of the actual
completed generalized entropy, and conditional uniqueness
already holds. Existence/coercivity remain separate.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

theorem actual_convex_state_exact_qes_global_minimum {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (S : DiskGradientL2→ℝ) (C : ConvexOn ℝ univ S)
    (F : DiskGradientL2→DiskGradientL2) (D : ∀x,StateDirectionalForceAt S x (F x))
    {eps : ℝ} (E : 0<eps) (u : periodicPhysicalClosure H P)
    (U : exactPeriodicQESResidual H P u (F (periodicHeightOperator H P u)) eps=0):
    ∀v:periodicPhysicalClosure H P,
      actualExactWeakGeneralizedEntropy H P S u eps≤actualExactWeakGeneralizedEntropy H P S v eps := by
  intro v
  let x:=periodicHeightOperator H P u
  let y:=periodicHeightOperator H P v
  have R:inner ℝ (exactPeriodicQESResidual H P u (F x) eps) (v-u)=0:=by rw [U,inner_zero_left]
  unfold exactPeriodicQESResidual at R
  rw [inner_add_left,real_inner_smul_left (exactPeriodicAreaForce H P u) (v-u) eps⁻¹,
    actual_exact_periodic_area_force_pair,periodic_height_force_pair,map_sub] at R
  change eps⁻¹*actualWeakAreaDirectionalVariation u.1 (v.1-u.1)+inner ℝ (F x) (y-x)=0 at R
  have A:=mul_le_mul_of_nonneg_left (actual_weak_area_supporting_inequality u.1 v.1) (inv_nonneg.mpr E.le)
  have B:=actual_convex_state_directional_support S C F D x y
  unfold actualExactWeakGeneralizedEntropy
  change weakPhysicalAreaDefect u.1/eps+S x≤weakPhysicalAreaDefect v.1/eps+S y
  have L:eps⁻¹*(weakPhysicalAreaDefect v.1-weakPhysicalAreaDefect u.1)=
    weakPhysicalAreaDefect v.1/eps-weakPhysicalAreaDefect u.1/eps:=by ring
  linarith only [A,B,R,L]

#print axioms actual_convex_state_exact_qes_global_minimum
end AdS4CFT3.DiskQES.Angular
