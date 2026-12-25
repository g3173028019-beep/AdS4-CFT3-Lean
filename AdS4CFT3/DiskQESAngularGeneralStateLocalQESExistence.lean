import AdS4CFT3.DiskQESAngularGeneralStateLocalHessian
import AdS4CFT3.DiskQESAngularRadialGeneralStatePhysicalEntropy

/-!
# A nonconvex general radially represented state can have a true locally stable QES
The supplied physical disk state need not be globally
convex. A small radial representative map yields actual
self-consistent exact weak stationarity. If its actual
second directional Hessian at those radial reconstructed
heights is bounded below by −M times the measured height
norm squared, with 3εM<1, the exact finite-slope radial
area ensures a local minimum along every complete
periodic physical trial line. This is a conditional
criterion on actual supplied quantum-state derivatives,
not an assertion of general QFT Hessian bounds.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_radial_general_state_locally_stable_qes_exists {eps K : ℝ}
    {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (Q : DiskGradientL2→ℝ)
    (Ψ : DiskGradientL2→DiskGradientL2) (R : ActualRadialStateRepresentative S Ψ)
    (D : ∀z,StateDirectionalForceAt Q z (Ψ z))
    (A : RadialHeightBall→DiskStateHessian)
    (D2 : ∀v:RadialHeightBall,StateSecondDirectionalForceAt Q (radialClosedHeightDiskL2 v.1) (A v))
    {M : ℝ} (M0 : 0≤M) (M1 : 3*eps*M<1)
    (A0 : ∀v:RadialHeightBall,∀z:DiskGradientL2,-M*‖z‖^2 ≤ inner ℝ (A v z) z):
    ∃v:RadialHeightBall,
      let T:=radial_general_feedback_affine_source S v
      let H:=radial_affine_graph_physical T
      let P:=radial_affine_graph_periodic eps (F v.1)
      let u:=radialAffineExactWeakQES T
      exactPeriodicQESResidual H P u (Ψ (periodicHeightOperator H P u)) eps=0 ∧
      (∀w:periodicPhysicalClosure H P,
        IsLocalMin (fun s:ℝ=>actualExactWeakGeneralizedEntropy H P Q (u+s • w) eps) 0) ∧
      Tendsto (radialGeneralExactPhysicalRegulatedEntropy S Q v) (𝓝[>] (0:ℝ))
        (𝓝 (-2*π/eps+actualExactWeakGeneralizedEntropy H P Q u eps)) := by
  obtain ⟨v,V⟩:=actual_radial_general_feedback_fixedpoint S
  refine ⟨v,?_⟩
  dsimp only
  let T:=radial_general_feedback_affine_source S v
  let H:=radial_affine_graph_physical T
  let P:=radial_affine_graph_periodic eps (F v.1)
  let u:=radialAffineExactWeakQES T
  have U:=actual_radial_general_state_exact_residual S Ψ R v V
  have E:periodicHeightOperator H P u=radialClosedHeightDiskL2 v.1:=
    radial_general_feedback_actual_measured_height S v V
  have B:StateSecondDirectionalForceAt Q (periodicHeightOperator H P u) (A v):=by rw [E];exact D2 v
  refine ⟨U,?_,actual_radial_general_exact_physical_entropy_limit S Q v⟩
  exact actual_qes_line_minimum_from_local_hessian H P Q Ψ D u (A v) B S.epsPos M0 M1 (A0 v)
    (actual_half_source_radial_scaled_slope_bound T (S.halfSmall v)) U

#print axioms actual_radial_general_state_locally_stable_qes_exists
end AdS4CFT3.DiskQES.Angular
