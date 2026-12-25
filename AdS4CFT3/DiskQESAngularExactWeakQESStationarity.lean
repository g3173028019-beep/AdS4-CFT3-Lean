import AdS4CFT3.DiskQESAngularExactWeakAreaForceVector
import AdS4CFT3.DiskQESAngularBoundedStateTaylorForce
import AdS4CFT3.DiskQESAngularPeriodicWeakStateOnShellEntropy
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Exact nonperturbative weak QES stationarity equation
Assume a supplied actual state entropy has the indicated
directional force at the true reconstructed L² height.
This is an explicit standard physical state input, not a
claim of computing an arbitrary QFT entropy. The complete
weak generalized entropy first variation sums the exact
nonpolynomial area force and the actual adjoint state
force. Vanishing along every actual periodic weak test is
equivalent to the exact projected residual equation; a
local minimum along every such line necessarily satisfies
it. No existence or classical smoothness is inferred.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def StateDirectionalForceAt (S : DiskGradientL2→ℝ) (z F : DiskGradientL2):Prop :=
  ∀w:DiskGradientL2,HasDerivAt (fun s:ℝ=>S (z+s • w)) (inner ℝ F w) 0

def actualExactWeakGeneralizedEntropy {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (S : DiskGradientL2→ℝ) (u : periodicPhysicalClosure H P) (eps : ℝ):ℝ :=
  weakPhysicalAreaDefect u.1/eps+S (periodicHeightOperator H P u)

def exactPeriodicQESResidual {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure H P) (F : DiskGradientL2) (eps : ℝ):periodicPhysicalClosure H P :=
  eps⁻¹ • exactPeriodicAreaForce H P u+periodicHeightForce H P F

theorem actual_exact_qes_first_variation {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (S : DiskGradientL2→ℝ) (u v : periodicPhysicalClosure H P)
    (F : DiskGradientL2) (D : StateDirectionalForceAt S (periodicHeightOperator H P u) F) (eps : ℝ):
    HasDerivAt (fun s:ℝ=>actualExactWeakGeneralizedEntropy H P S (u+s • v) eps)
      (inner ℝ (exactPeriodicQESResidual H P u F eps) v) 0 := by
  have A:HasDerivAt (fun s:ℝ=>weakPhysicalAreaDefect (u.1+s • v.1)/eps)
      (actualWeakAreaDirectionalVariation u.1 v.1/eps) 0:=
    (actual_weak_area_first_variation u.1 v.1).div_const eps
  have B:=D (periodicHeightOperator H P v)
  have C:=A.add B
  have E:(fun s:ℝ=>actualExactWeakGeneralizedEntropy H P S (u+s • v) eps)=
      fun s=>weakPhysicalAreaDefect (u.1+s • v.1)/eps+
        S (periodicHeightOperator H P u+s • periodicHeightOperator H P v):=by
    funext s
    unfold actualExactWeakGeneralizedEntropy
    rw [map_add,map_smul]
    rfl
  rw [E]
  unfold exactPeriodicQESResidual
  rw [inner_add_left,real_inner_smul_left (exactPeriodicAreaForce H P u) v eps⁻¹,actual_exact_periodic_area_force_pair,periodic_height_force_pair]
  convert C using 1 <;>ring

theorem actual_exact_qes_residual_iff_stationarity {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (S : DiskGradientL2→ℝ) (u : periodicPhysicalClosure H P)
    (F : DiskGradientL2) (D : StateDirectionalForceAt S (periodicHeightOperator H P u) F) (eps : ℝ):
    exactPeriodicQESResidual H P u F eps=0 ↔
      ∀v:periodicPhysicalClosure H P,HasDerivAt (fun s:ℝ=>actualExactWeakGeneralizedEntropy H P S (u+s • v) eps) 0 0 := by
  constructor
  · intro E v
    have A:=actual_exact_qes_first_variation H P S u v F D eps
    rw [E,inner_zero_left] at A
    exact A
  · intro E
    let r:=exactPeriodicQESResidual H P u F eps
    have A:inner ℝ r r=0:=(actual_exact_qes_first_variation H P S u r F D eps).deriv.symm.trans (E r).deriv
    rw [real_inner_self_eq_norm_sq] at A
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp A)

theorem actual_exact_qes_line_minimum_necessary {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (S : DiskGradientL2→ℝ) (u : periodicPhysicalClosure H P)
    (F : DiskGradientL2) (D : StateDirectionalForceAt S (periodicHeightOperator H P u) F)
    (eps : ℝ) (M : ∀v:periodicPhysicalClosure H P,
      IsLocalMin (fun s:ℝ=>actualExactWeakGeneralizedEntropy H P S (u+s • v) eps) 0):
    exactPeriodicQESResidual H P u F eps=0 := by
  apply (actual_exact_qes_residual_iff_stationarity H P S u F D eps).mpr
  intro v
  have E:=actual_exact_qes_first_variation H P S u v F D eps
  have A:inner ℝ (exactPeriodicQESResidual H P u F eps) v=0:=E.deriv.symm.trans (M v).deriv_eq_zero
  rwa [A] at E

theorem actual_periodic_bounded_state_qes_residual_iff {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce)
    (SK : ∀x y,inner ℝ (K x) y=inner ℝ x (K y)) (ST : SymmetricDiskThirdForce T)
    (u : periodicPhysicalClosure H P) (eps : ℝ):
    exactPeriodicQESResidual H P u (boundedStateTaylorForce F K T (periodicHeightOperator H P u)) eps=0 ↔
      ∀v:periodicPhysicalClosure H P,HasDerivAt (fun s:ℝ=>periodicWeakStateShapeEntropy H P F K T (u+s • v) eps) 0 0 :=
  actual_exact_qes_residual_iff_stationarity H P (boundedStateTaylorEntropy F K T) u _
    (bounded_state_taylor_actual_directional_derivative F K T SK ST _) eps

#print axioms actual_exact_qes_residual_iff_stationarity
#print axioms actual_exact_qes_line_minimum_necessary
#print axioms actual_periodic_bounded_state_qes_residual_iff
end AdS4CFT3.DiskQES.Angular
