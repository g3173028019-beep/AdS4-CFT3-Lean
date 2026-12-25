import AdS4CFT3.DiskQESAngularAxisSingularSlopeDivergence
import AdS4CFT3.DiskQESAngularGalerkinUniformBallObstruction

/-!
# No common positive scaled-slope ball in a dense physical Galerkin family
The actual admissible axis-singular physical trial is
in every complete periodic physical gradient space,
has finite physical energy, and its exact scaled slope
is essentially unbounded. Thus no constant can control
AE scaled-gradient square by the physical Hilbert norm
squared on this full space. Combined with the actual
strong-limit preservation of AE slope inequalities, any
dense sequence of actual trial subspaces necessarily
fails the same positive-radius scaled-slope ball condition
on at least one stage. This is a genuine obstruction to
deriving full nonradial existence from finite-dimensional
small-force estimates with a shared radius. It does not
preclude uniform bounds on the specific stationary
solutions obtained from a fixed physical state.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def axisSingularPeriodicDirection {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):periodicPhysicalClosure H P :=
  ⟨diskEnergyVector axis_singular_physical_trial_admissible,
    periodic_gradient_mem H P axis_singular_physical_trial_admissible axis_singular_physical_trial_periodic⟩

theorem actual_periodic_physical_no_global_scaled_slope_bound {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    ¬∃C:ℝ,∀u:periodicPhysicalClosure H P,
      ∀ᵐx ∂diskMeasure,x.1^2*((u.1 0 x)^2+(u.1 1 x)^2)≤C*‖u‖^2 := by
  rintro ⟨C,B⟩
  let u:=axisSingularPeriodicDirection H P
  exact actual_axis_singular_weighted_trial_no_scaled_slope_bound (C*‖u‖^2) (B u)

theorem actual_dense_galerkin_no_shared_positive_slope_ball {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (W : ℕ→Submodule ℝ (periodicPhysicalClosure H P))
    (D : Dense (⋃n:ℕ,(W n:Set (periodicPhysicalClosure H P))))
    {r : ℝ} (R : 0<r):
    ¬∀n,PhysicalGalerkinScaledSlopeBall H P (W n) r := by
  intro B
  apply actual_periodic_physical_no_global_scaled_slope_bound H P
  refine ⟨4/r^2,?_⟩
  intro u
  have A:=actual_uniform_galerkin_slope_ball_implies_global_scaled_slope_bound H P W D R B u
  exact A.mono fun x X=>X.trans_eq (by ring)

theorem actual_dense_galerkin_some_trial_violates_any_radius {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (W : ℕ→Submodule ℝ (periodicPhysicalClosure H P))
    (D : Dense (⋃n:ℕ,(W n:Set (periodicPhysicalClosure H P))))
    {r : ℝ} (R : 0<r):
    ∃n,∃u:W n,‖u‖≤r ∧ ¬(∀ᵐx ∂diskMeasure,x.1^2*((u.1.1 0 x)^2+(u.1.1 1 x)^2)≤1) := by
  by_contra B
  apply actual_dense_galerkin_no_shared_positive_slope_ball H P W D R
  intro n u U
  by_contra A
  exact B ⟨n,u,U,A⟩

#print axioms actual_periodic_physical_no_global_scaled_slope_bound
#print axioms actual_dense_galerkin_no_shared_positive_slope_ball
end AdS4CFT3.DiskQES.Angular
