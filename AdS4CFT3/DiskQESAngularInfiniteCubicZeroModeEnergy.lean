import AdS4CFT3.DiskQESAngularInfiniteCubicZeroModeProjection

/-!
# Exact zero-mode energy inside the full periodic cubic correction

The checked regular radial primitive has exactly the same
weak pairings as the full correction against all genuine
radial trials, including itself. Therefore its energy
splits orthogonally from the remaining nonaxisymmetric
weak correction. It is the unique radial finite physical
gradient solving the true radial mixed-source weak problem;
the statement does not assume that the rest of the
infinite correction already has classical regularity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_cubic_mean_gradient_unique {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {f : ℝ→ℝ} (G : PhysicalFiniteGraph (radialPhysicalTrialGraph f))
    (W : ∀k:ℝ→ℝ,∀K : PhysicalFiniteGraph (radialPhysicalTrialGraph k),
      inner ℝ (diskEnergyVector G) (diskEnergyVector K)=
        cubicGraphWeakWork (infiniteClosedGraph n α j) (radialPhysicalTrialGraph k)):
    diskEnergyVector G=diskEnergyVector (actual_cubic_mean_graph_physical H α) := by
  let h:=infiniteClosedGraph n α j
  have G0:PhysicalFiniteGraph (radialPhysicalTrialGraph (actualCubicMeanPrimitive h)):=
    actual_cubic_mean_graph_physical H α
  let u:=diskEnergyVector G
  let v:=diskEnergyVector G0
  have A:inner ℝ u u=inner ℝ v u:=by
    rw [W f G,disk_energy_inner_exact]
    exact (actual_cubic_mean_radial_weak H α O G).symm
  have B:inner ℝ u v=inner ℝ v v:=by
    rw [W (actualCubicMeanPrimitive h) G0,disk_energy_inner_exact]
    exact (actual_cubic_mean_radial_weak H α O G0).symm
  have C:inner ℝ (u-v) (u-v)=0:=by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,A,B]
    ring
  have D:‖u-v‖^2=0:=by rwa [real_inner_self_eq_norm_sq] at C
  have D0:‖u-v‖=0:=by nlinarith only [D,sq_nonneg ‖u-v‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp D0)

theorem actual_cubic_zero_mode_energy_split {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    let h:=infiniteClosedGraph n α j
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let v:=diskEnergyVector (actual_cubic_mean_graph_physical H α)
    inner ℝ (u-v) v=0 ∧ ‖u‖^2=‖v‖^2+‖u-v‖^2 ∧ ‖v‖≤‖u‖ := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H0:=infinite_closed_graph_physical H.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
  have G:PhysicalFiniteGraph (radialPhysicalTrialGraph (actualCubicMeanPrimitive h)):=actual_cubic_mean_graph_physical H α
  let v:=diskEnergyVector G
  have E:inner ℝ u v=inner ℝ v v:=periodic_cubic_zero_mode_pairing H α O G
  have Z:inner ℝ (u-v) v=0:=by rw [inner_sub_left,E,sub_self]
  have L:‖u‖^2=‖v‖^2+‖u-v‖^2:=by
    calc
      ‖u‖^2=‖(u-v)+v‖^2:=by rw [sub_add_cancel]
      _=_:=by rw [norm_add_sq_real,Z,mul_zero,add_zero,add_comm]
  have W:‖v‖^2≤‖u‖^2:=by linarith only [L,sq_nonneg ‖u-v‖]
  exact ⟨Z,L,(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp W⟩

#print axioms actual_cubic_mean_gradient_unique
#print axioms actual_cubic_zero_mode_energy_split
end AdS4CFT3.DiskQES.Angular
