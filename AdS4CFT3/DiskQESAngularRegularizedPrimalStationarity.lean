import AdS4CFT3.DiskQESAngularRegularizedPrimalMinimum

/-!
# Exact full weak stationarity of the genuinely regularized physical primal
The actual nonlinear area first variation, affine
state work, and true quadratic energy regularizer
give an explicit projected force equation
P A'[u]+ε H*F+λu=0. The positive-λ minimum necessarily
obeys this equation against every complete periodic
weak direction. No Galerkin truncation and no alleged
unregularized residual zero are involved.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def regularizedPhysicalPrimalResidual {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps l : ℝ)
    (u : periodicPhysicalClosure H P):periodicPhysicalClosure H P:=
  exactPeriodicAreaForce H P u+eps • periodicHeightForce H P F+l • u

theorem actual_regularized_norm_line_derivative {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (u v : periodicPhysicalClosure H P) (l : ℝ):
    HasDerivAt (fun s:ℝ=>l*‖u+s • v‖^2/2) (l*inner ℝ u v) 0 := by
  have E:(fun s:ℝ=>l*‖u+s • v‖^2/2)=
      fun s=>l*(‖u‖^2+2*s*inner ℝ u v+s^2*‖v‖^2)/2:=by
    funext s
    rw [norm_add_sq_real,real_inner_smul_right u v s,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  rw [E]
  have A:HasDerivAt (fun s:ℝ=>2*s*inner ℝ u v) (2*inner ℝ u v) 0:=by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (inner ℝ u v)
  have B:HasDerivAt (fun s:ℝ=>s^2*‖v‖^2) 0 0:=by
    simpa using (hasDerivAt_pow 2 (0:ℝ)).mul_const (‖v‖^2)
  convert (((A.const_add (‖u‖^2)).add B).const_mul l).div_const 2 using 1 <;>ring

theorem actual_regularized_physical_primal_first_variation {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps l : ℝ) (u v : periodicPhysicalClosure H P):
    HasDerivAt (fun s:ℝ=>regularizedPhysicalAffinePrimal H P F eps l (u+s • v))
      (inner ℝ (regularizedPhysicalPrimalResidual H P F eps l u) v) 0 := by
  have A:=actual_weak_area_first_variation u.1 v.1
  have B:HasDerivAt (fun s:ℝ=>eps*(inner ℝ F (periodicHeightOperator H P u)+
      s*inner ℝ F (periodicHeightOperator H P v))) (eps*inner ℝ F (periodicHeightOperator H P v)) 0:=by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ F (periodicHeightOperator H P v))).const_add
      (inner ℝ F (periodicHeightOperator H P u))).const_mul eps
  have C:=actual_regularized_norm_line_derivative H P u v l
  have E:(fun s:ℝ=>regularizedPhysicalAffinePrimal H P F eps l (u+s • v))=
      fun s=>weakPhysicalAreaDefect (u.1+s • v.1)+
        eps*(inner ℝ F (periodicHeightOperator H P u)+s*inner ℝ F (periodicHeightOperator H P v))+
        l*‖u+s • v‖^2/2:=by
    funext s
    unfold regularizedPhysicalAffinePrimal physicalUnnormalizedAffineEntropy
    rw [map_add,map_smul,inner_add_right,real_inner_smul_right]
    rfl
  rw [E]
  unfold regularizedPhysicalPrimalResidual
  rw [inner_add_left,inner_add_left,real_inner_smul_left (periodicHeightForce H P F) v eps,
    real_inner_smul_left u v l,actual_exact_periodic_area_force_pair,periodic_height_force_pair]
  exact (A.add B).add C

theorem actual_regularized_physical_primal_minimum_residual {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps l : ℝ) (u : periodicPhysicalClosure H P)
    (U : ∀v:periodicPhysicalClosure H P,regularizedPhysicalAffinePrimal H P F eps l u≤
      regularizedPhysicalAffinePrimal H P F eps l v):
    regularizedPhysicalPrimalResidual H P F eps l u=0 := by
  let r:=regularizedPhysicalPrimalResidual H P F eps l u
  have M:IsLocalMin (fun s:ℝ=>regularizedPhysicalAffinePrimal H P F eps l (u+s • r)) 0:=by
    apply IsMinOn.isLocalMin (s:=univ) ?_ (univ_mem)
    intro s S
    change regularizedPhysicalAffinePrimal H P F eps l (u+(0:ℝ) • r)≤regularizedPhysicalAffinePrimal H P F eps l (u+s • r)
    simpa only [zero_smul,add_zero] using U (u+s • r)
  have A:inner ℝ r r=0:=(actual_regularized_physical_primal_first_variation H P F eps l u r).deriv.symm.trans M.deriv_eq_zero
  rw [real_inner_self_eq_norm_sq] at A
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp A)

#print axioms actual_regularized_physical_primal_minimum_residual
end AdS4CFT3.DiskQES.Angular
