import AdS4CFT3.DiskQESAngularExactWeakAreaLocalEllipticity
import AdS4CFT3.DiskQESAngularRadialGeneralStateQES
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# A local Hessian criterion for an actual supplied physical state entropy
Convexity of the full supplied state entropy is stronger
than needed for local QES stability. Require the actual
directional first force and actual second directional
derivative at the reconstructed height, with lower bound
−M‖δz‖². The exact half-subcritical radial area has
finite-slope Hessian ≥‖δu‖²/3, and the true canonical
height reconstruction has norm ≤1. If 3εM<1, exact
weak stationarity implies a local minimum along every
complete periodic physical line, irrespective of global
state convexity. The state Hessian input is explicit;
no claim concerning an unknown QFT entropy is inferred.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def StateSecondDirectionalForceAt (Q : DiskGradientL2→ℝ) (z : DiskGradientL2) (K : DiskStateHessian):Prop :=
  ∀w:DiskGradientL2,HasDerivAt (fun s:ℝ=>deriv (fun c:ℝ=>Q (z+c • w)) s) (inner ℝ (K w) w) 0

theorem actual_weak_area_line_hasDerivAt (u v : DiskEnergyHilbert) (s : ℝ):
    HasDerivAt (fun c:ℝ=>weakPhysicalAreaDefect (u+c • v))
      (deriv (fun c:ℝ=>weakPhysicalAreaDefect (u+c • v)) s) s := by
  have A:HasDerivAt (fun c:ℝ=>weakPhysicalAreaDefect (u+s • v+c • v))
      (actualWeakAreaDirectionalVariation (u+s • v) v) (s-s):=by
    rw [sub_self]
    exact actual_weak_area_first_variation (u+s • v) v
  have H0:HasDerivAt (fun c:ℝ=>c-s) 1 s:=(hasDerivAt_id s).sub_const s
  have B:=A.comp_of_eq s H0 rfl
  have E:(fun c:ℝ=>weakPhysicalAreaDefect (u+s • v+(c-s) • v))=
      (fun c=>weakPhysicalAreaDefect (u+c • v)):=by
    funext c
    congr 1
    module
  change HasDerivAt (fun c:ℝ=>weakPhysicalAreaDefect (u+s • v+(c-s) • v))
    (actualWeakAreaDirectionalVariation (u+s • v) v*1) s at B
  rw [E,mul_one] at B
  rw [actual_weak_area_deriv_on_line]
  exact B

theorem actual_state_line_hasDerivAt (Q : DiskGradientL2→ℝ) (Ψ : DiskGradientL2→DiskGradientL2)
    (D : ∀z,StateDirectionalForceAt Q z (Ψ z)) (z w : DiskGradientL2) (s : ℝ):
    HasDerivAt (fun c:ℝ=>Q (z+c • w)) (deriv (fun c:ℝ=>Q (z+c • w)) s) s := by
  have A:HasDerivAt (fun c:ℝ=>Q (z+s • w+c • w)) (inner ℝ (Ψ (z+s • w)) w) (s-s):=by
    rw [sub_self]
    exact D (z+s • w) w
  have H0:HasDerivAt (fun c:ℝ=>c-s) 1 s:=(hasDerivAt_id s).sub_const s
  have B:=A.comp_of_eq s H0 rfl
  have E:(fun c:ℝ=>Q (z+s • w+(c-s) • w))=(fun c=>Q (z+c • w)):=by
    funext c
    congr 1
    module
  change HasDerivAt (fun c:ℝ=>Q (z+s • w+(c-s) • w)) (inner ℝ (Ψ (z+s • w)) w*1) s at B
  rw [E,mul_one] at B
  rw [B.deriv]
  exact B

theorem actual_general_state_line_derivative {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (Q : DiskGradientL2→ℝ) (Ψ : DiskGradientL2→DiskGradientL2)
    (D : ∀z,StateDirectionalForceAt Q z (Ψ z)) (u v : periodicPhysicalClosure H P) (eps s : ℝ):
    deriv (fun c:ℝ=>actualExactWeakGeneralizedEntropy H P Q (u+c • v) eps) s=
      deriv (fun c:ℝ=>weakPhysicalAreaDefect (u.1+c • v.1)) s/eps+
      deriv (fun c:ℝ=>Q (periodicHeightOperator H P u+c • periodicHeightOperator H P v)) s := by
  have A:=(actual_weak_area_line_hasDerivAt u.1 v.1 s).div_const eps
  have B:=actual_state_line_hasDerivAt Q Ψ D (periodicHeightOperator H P u) (periodicHeightOperator H P v) s
  have C:=A.add B
  have E:(fun c:ℝ=>actualExactWeakGeneralizedEntropy H P Q (u+c • v) eps)=
      fun c=>weakPhysicalAreaDefect (u.1+c • v.1)/eps+Q (periodicHeightOperator H P u+c • periodicHeightOperator H P v):=by
    funext c
    unfold actualExactWeakGeneralizedEntropy
    rw [map_add,map_smul]
    rfl
  rw [E]
  change HasDerivAt (fun c:ℝ=>weakPhysicalAreaDefect (u.1+c • v.1)/eps+Q (periodicHeightOperator H P u+c • periodicHeightOperator H P v))
    (deriv (fun c:ℝ=>weakPhysicalAreaDefect (u.1+c • v.1)) s/eps+deriv (fun c:ℝ=>Q (periodicHeightOperator H P u+c • periodicHeightOperator H P v)) s) s at C
  exact C.deriv

theorem actual_general_state_second_variation {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (Q : DiskGradientL2→ℝ) (Ψ : DiskGradientL2→DiskGradientL2)
    (D : ∀z,StateDirectionalForceAt Q z (Ψ z)) (u v : periodicPhysicalClosure H P)
    (K : DiskStateHessian) (D2 : StateSecondDirectionalForceAt Q (periodicHeightOperator H P u) K) (eps : ℝ):
    HasDerivAt (fun s:ℝ=>deriv (fun c:ℝ=>actualExactWeakGeneralizedEntropy H P Q (u+c • v) eps) s)
      (actualWeakAreaSecondVariation u.1 v.1/eps+
        inner ℝ (K (periodicHeightOperator H P v)) (periodicHeightOperator H P v)) 0 := by
  rw [show (fun s:ℝ=>deriv (fun c:ℝ=>actualExactWeakGeneralizedEntropy H P Q (u+c • v) eps) s)=
    fun s=>deriv (fun c:ℝ=>weakPhysicalAreaDefect (u.1+c • v.1)) s/eps+
      deriv (fun c:ℝ=>Q (periodicHeightOperator H P u+c • periodicHeightOperator H P v)) s
    from funext (actual_general_state_line_derivative H P Q Ψ D u v eps)]
  exact ((actual_weak_area_second_variation u.1 v.1).div_const eps).add (D2 (periodicHeightOperator H P v))

theorem actual_qes_line_minimum_from_local_hessian {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (Q : DiskGradientL2→ℝ) (Ψ : DiskGradientL2→DiskGradientL2)
    (D : ∀z,StateDirectionalForceAt Q z (Ψ z)) (u : periodicPhysicalClosure H P)
    (K : DiskStateHessian) (D2 : StateSecondDirectionalForceAt Q (periodicHeightOperator H P u) K)
    {eps M : ℝ} (E : 0<eps) (M0 : 0≤M) (M1 : 3*eps*M<1)
    (K0 : ∀z:DiskGradientL2,-M*‖z‖^2 ≤ inner ℝ (K z) z)
    (A0 : ∀ᵐx ∂diskMeasure,x.1^2*((u.1 0 x)^2+(u.1 1 x)^2)≤1)
    (U : exactPeriodicQESResidual H P u (Ψ (periodicHeightOperator H P u)) eps=0):
    ∀v:periodicPhysicalClosure H P,IsLocalMin (fun s:ℝ=>actualExactWeakGeneralizedEntropy H P Q (u+s • v) eps) 0 := by
  intro v
  by_cases V:v=0
  · subst v
    simp only [smul_zero,add_zero]
    exact isLocalMin_const
  · have A:=actual_weak_area_local_hessian_ellipticity v.1 A0
    have B:=periodic_height_operator_norm_bound H P v
    have C:‖periodicHeightOperator H P v‖^2≤‖v‖^2:=(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr B
    have N:0<‖v‖:=norm_pos_iff.mpr V
    have L:0<1/3-eps*M:=by linarith only [M1]
    have K1:=K0 (periodicHeightOperator H P v)
    have K2:=mul_le_mul_of_nonneg_left K1 E.le
    have K3:=mul_le_mul_of_nonneg_left C (mul_nonneg E.le M0)
    have L0:=mul_pos L (sq_pos_of_pos N)
    change ‖v‖^2/3≤actualWeakAreaSecondVariation u.1 v.1 at A
    have Z:0<actualWeakAreaSecondVariation u.1 v.1+
      eps*inner ℝ (K (periodicHeightOperator H P v)) (periodicHeightOperator H P v):=by
      nlinarith only [A,K2,K3,L0]
    have Z0:=div_pos Z E
    have Z1:0<actualWeakAreaSecondVariation u.1 v.1/eps+
      inner ℝ (K (periodicHeightOperator H P v)) (periodicHeightOperator H P v):=by
      convert Z0 using 1
      field_simp [E.ne']
    have F1:HasDerivAt (fun s:ℝ=>actualExactWeakGeneralizedEntropy H P Q (u+s • v) eps) 0 0:=
      (actual_exact_qes_residual_iff_stationarity H P Q u _ (D _) eps).mp U v
    have F2:=actual_general_state_second_variation H P Q Ψ D u v K D2 eps
    exact isLocalMin_of_deriv_deriv_pos (by rwa [F2.deriv]) F1.deriv F1.continuousAt

#print axioms actual_general_state_second_variation
#print axioms actual_qes_line_minimum_from_local_hessian
end AdS4CFT3.DiskQES.Angular
