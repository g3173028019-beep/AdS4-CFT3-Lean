import AdS4CFT3.DiskQESAngularCompatibleNonradialExactWork
import AdS4CFT3.DiskQESAngularExactConvexStateGlobalMinimum

/-!
# Exact nonradial weak QES from a compatible prescribed compact flux model
The actual reconstructed physical surface has the given
two nonlinear momentum components. Its prescribed affine
state is the genuine compact physical divergence force.
The full actual physical periodic Green identity cancels
the genuine weak work for EVERY physical periodic test.
Density in the complete periodic gradient space gives
the exact projected residual zero, not merely a
Galerkin equation. Convex affine state entropy and strict
area monotonicity yield a unique global weak minimizer.
This is a constructive compatible-flux state model,
rather than existence for an arbitrary assigned divergence
without the inverse curl condition.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_periodic_exact_residual_of_all_test_work {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (u : periodicPhysicalClosure H P)
    (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (A : ∀g:ℝ→ℝ→ℝ,∀G:PhysicalFiniteGraph g,CirclePeriodicGraph g →
      actualWeakAreaDirectionalVariation u.1 (diskEnergyVector G)+eps*inner ℝ F (diskPhysicalHeightL2 G)=0):
    exactPeriodicQESResidual H P u F eps=0 := by
  let r:=exactPeriodicQESResidual H P u F eps
  have W:∀g : ℝ→ℝ→ℝ,∀G : PhysicalFiniteGraph g,∀Q : CirclePeriodicGraph g,
      inner ℝ r.1 (diskEnergyVector G)=0:=by
    intro g G Q
    let v:periodicPhysicalClosure H P:=⟨diskEnergyVector G,periodic_gradient_mem H P G Q⟩
    change inner ℝ r v=0
    unfold r exactPeriodicQESResidual
    rw [inner_add_left,real_inner_smul_left (exactPeriodicAreaForce H P u) v eps⁻¹,
      actual_exact_periodic_area_force_pair,periodic_height_force_pair,periodic_height_operator_actual H P G Q]
    have B:=A g G Q
    change eps⁻¹*actualWeakAreaDirectionalVariation u.1 (diskEnergyVector G)+inner ℝ F (diskPhysicalHeightL2 G)=0
    field_simp [E.ne']
    linarith only [B]
  obtain ⟨g,L⟩:=periodic_closure_actual_approximants H P r.2
  have K:Tendsto (fun _ : ℕ=>r.1) atTop (𝓝 r.1):=tendsto_const_nhds
  have N:=K.inner (𝕜:=ℝ) L
  have Z:Tendsto (fun n=>inner ℝ r.1 (diskEnergyVector (g n).2.1)) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr
    intro n
    exact (W (g n).1 (g n).2.1 (g n).2.2).symm
  have R:inner ℝ r r=0:=tendsto_nhds_unique N Z
  rw [real_inner_self_eq_norm_sq] at R
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp R)

def compatibleNonradialExactWeakQES {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K):
    periodicPhysicalClosure (compatible_nonradial_flux_graph_physical S) (compatible_nonradial_flux_graph_periodic S) :=
  periodicLeadingVector (compatible_nonradial_flux_graph_physical S) (compatible_nonradial_flux_graph_periodic S)

theorem actual_compatible_nonradial_exact_qes_residual {a b eps : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (E : 0<eps):
    exactPeriodicQESResidual (compatible_nonradial_flux_graph_physical S) (compatible_nonradial_flux_graph_periodic S)
      (compatibleNonradialExactWeakQES S) (compatibleNonradialStateForce S eps) eps=0 :=
  actual_periodic_exact_residual_of_all_test_work (compatible_nonradial_flux_graph_physical S)
    (compatible_nonradial_flux_graph_periodic S) (compatibleNonradialExactWeakQES S) (compatibleNonradialStateForce S eps)
    E (fun g G P=>actual_compatible_nonradial_all_periodic_test_equation S E G P)

theorem actual_compatible_nonradial_qes_exists_unique {a b eps : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (E : 0<eps):
    let H:=compatible_nonradial_flux_graph_physical S
    let P:=compatible_nonradial_flux_graph_periodic S
    ∃!u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u (compatibleNonradialStateForce S eps) eps=0 := by
  dsimp only
  let H:=compatible_nonradial_flux_graph_physical S
  let P:=compatible_nonradial_flux_graph_periodic S
  let u:=compatibleNonradialExactWeakQES S
  have U:=actual_compatible_nonradial_exact_qes_residual S E
  refine ⟨u,U,?_⟩
  intro v V
  exact exact_monotone_state_qes_unique H P (fun _=>compatibleNonradialStateForce S eps)
    (by intro x y;simp) E v u V U

theorem actual_compatible_nonradial_qes_global_minimum {a b eps : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (E : 0<eps):
    let H:=compatible_nonradial_flux_graph_physical S
    let P:=compatible_nonradial_flux_graph_periodic S
    let u:=compatibleNonradialExactWeakQES S
    ∀v:periodicPhysicalClosure H P,
      actualExactWeakGeneralizedEntropy H P (compatibleNonradialStateEntropy S eps) u eps≤
      actualExactWeakGeneralizedEntropy H P (compatibleNonradialStateEntropy S eps) v eps :=
  actual_convex_state_exact_qes_global_minimum (compatible_nonradial_flux_graph_physical S)
    (compatible_nonradial_flux_graph_periodic S) _ (compatible_nonradial_state_entropy_convex S eps)
    (fun _=>compatibleNonradialStateForce S eps) (compatible_nonradial_state_directional_force S eps)
    E _ (actual_compatible_nonradial_exact_qes_residual S E)

#print axioms actual_periodic_exact_residual_of_all_test_work
#print axioms actual_compatible_nonradial_exact_qes_residual
#print axioms actual_compatible_nonradial_qes_exists_unique
#print axioms actual_compatible_nonradial_qes_global_minimum
end AdS4CFT3.DiskQES.Angular
