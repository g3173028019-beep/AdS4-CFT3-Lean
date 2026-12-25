import AdS4CFT3.DiskQESAngularAffineQESDualReconstructionCriterion
import AdS4CFT3.DiskQESAngularExactAreaSupportingInequality
import AdS4CFT3.DiskQESAngularWeakEnergyAreaContinuity

/-!
# Genuine quadratic regularization of the complete affine QES primal energy
For the actual periodic physical gradient space, the
unnormalized generalized entropy is A[u]+ε⟨F,Hu⟩.
Add a positive λ/2‖u‖². The exact area midpoint
convexity follows from the already proved true area
supporting inequality. Hence the regularized physical
energy is continuous and uniformly strongly midpoint
convex, with gap λ‖u−v‖²/8. No artificial global
quadratic coercivity of the unregularized area is used.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalUnnormalizedAffineEntropy {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (u : periodicPhysicalClosure H P):ℝ:=
  weakPhysicalAreaDefect u.1+eps*inner ℝ F (periodicHeightOperator H P u)

def regularizedPhysicalAffinePrimal {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps l : ℝ) (u : periodicPhysicalClosure H P):ℝ:=
  physicalUnnormalizedAffineEntropy H P F eps u+l*‖u‖^2/2

theorem actual_weak_area_midpoint_convex (u v : DiskEnergyHilbert):
    weakPhysicalAreaDefect ((1/2:ℝ) • (u+v))≤(weakPhysicalAreaDefect u+weakPhysicalAreaDefect v)/2 := by
  let m:DiskEnergyHilbert:=(1/2:ℝ) • (u+v)
  have A:=actual_weak_area_supporting_inequality m u
  have B:=actual_weak_area_supporting_inequality m v
  rw [←exact_weak_area_force_pair,inner_sub_right] at A B
  have K:inner ℝ (exactWeakAreaForceVector m) m=
      (inner ℝ (exactWeakAreaForceVector m) u+inner ℝ (exactWeakAreaForceVector m) v)/2:=by
    conv_lhs => rw [show m=(1/2:ℝ) • (u+v) from rfl]
    rw [real_inner_smul_right,inner_add_right]
    ring
  linarith only [A,B,K]

theorem actual_physical_affine_entropy_midpoint {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (u v : periodicPhysicalClosure H P):
    physicalUnnormalizedAffineEntropy H P F eps ((1/2:ℝ) • (u+v))≤
      (physicalUnnormalizedAffineEntropy H P F eps u+physicalUnnormalizedAffineEntropy H P F eps v)/2 := by
  have A:=actual_weak_area_midpoint_convex u.1 v.1
  unfold physicalUnnormalizedAffineEntropy
  rw [map_smul,map_add,real_inner_smul_right,inner_add_right]
  change weakPhysicalAreaDefect ((1/2:ℝ) • (u.1+v.1))+_≤_
  linarith only [A]

theorem actual_physical_midpoint_norm_identity {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (u v : periodicPhysicalClosure H P):
    ‖(1/2:ℝ) • (u+v)‖^2+‖u-v‖^2/4=(‖u‖^2+‖v‖^2)/2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0≤(1/2:ℝ) by norm_num),mul_pow]
  have A:=norm_add_sq_real u v
  have B:=norm_sub_sq_real u v
  linarith only [A,B]

theorem actual_regularized_physical_primal_midpoint_strong {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l)
    (u v : periodicPhysicalClosure H P):
    regularizedPhysicalAffinePrimal H P F eps l ((1/2:ℝ) • (u+v))+l*‖u-v‖^2/8≤
      (regularizedPhysicalAffinePrimal H P F eps l u+regularizedPhysicalAffinePrimal H P F eps l v)/2 := by
  have A:=actual_physical_affine_entropy_midpoint H P F eps u v
  have B:=congrArg (fun z=>l*z) (actual_physical_midpoint_norm_identity H P u v)
  unfold regularizedPhysicalAffinePrimal
  linarith only [A,B]

theorem actual_regularized_physical_primal_continuous {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps l : ℝ):
    Continuous (regularizedPhysicalAffinePrimal H P F eps l) := by
  unfold regularizedPhysicalAffinePrimal physicalUnnormalizedAffineEntropy
  exact ((weak_physical_area_continuity.comp continuous_subtype_val).add
    ((continuous_const.inner (periodicHeightOperator H P).continuous).const_mul eps)).add
    (((continuous_norm.pow 2).const_mul l).div_const 2)

#print axioms actual_regularized_physical_primal_midpoint_strong
end AdS4CFT3.DiskQES.Angular
