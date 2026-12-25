import AdS4CFT3.DiskQESAngularClosedModeHeightFromEnergy
import AdS4CFT3.DiskQESAngularActualSourceDerivativeMoments
import AdS4CFT3.DiskQESAngularCubicModeDualEnergyBound

/-!
# Physical angular Sobolev input gives stronger actual corrected spectral energy
Assume the two actual weighted cubic source-current components
have one true square-integrable angular derivative and
C¹ periodic angular slices. Then the true two-phase dual
source moment energy has summable q² by physical product
Parseval applied to those derivatives. The actual corrected
positive mode pair's finite energy is bounded by precisely
these source modes, so its genuine q²-weighted energies
are summable as well. The assumption is explicit and on
the physical leading cubic source, not on the unknown
corrected solution or an arbitrary QFT entropy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def cubicWeightedRadialSource (h : ℝ→ℝ→ℝ) (x : ℝ×ℝ) :=
  cubicWeakMultiplier h x*physicalWeightedR h x

def cubicWeightedAngularSource (h : ℝ→ℝ→ℝ) (x : ℝ×ℝ) :=
  cubicWeakMultiplier h x*physicalWeightedA h x

def PhysicalCubicSourceAngularRegularity (h : ℝ→ℝ→ℝ) :=
  PhysicalAngularSourceRegularity (cubicWeightedRadialSource h) ∧
  PhysicalAngularSourceRegularity (cubicWeightedAngularSource h)

theorem actual_cubic_dual_pair_signed_density (h : ℝ→ℝ→ℝ) (q : ℕ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    physicalCubicDualModeDensity h q 0 t+physicalCubicDualModeDensity h q (0-π/2) t=
      physicalSignedMomentDensity (cubicWeightedRadialSource h) (q:ℤ) t+
      physicalSignedMomentDensity (cubicWeightedAngularSource h) (q:ℤ) t := by
  unfold physicalCubicDualModeDensity
  rw [cubic_radial_source_moment_normalized_eq q 0 t T,
    cubic_radial_source_moment_normalized_eq q (0-π/2) t T,
    cubic_angular_source_moment_normalized_eq q 0 t T,
    cubic_angular_source_moment_normalized_eq q (0-π/2) t T,
    physical_signed_density_nat,physical_signed_density_nat]
  change (weakPointwiseCosMoment (cubicWeightedRadialSource h) q 0 t)^2+
        (weakPointwiseSinMoment (cubicWeightedAngularSource h) q 0 t)^2+
      ((weakPointwiseCosMoment (cubicWeightedRadialSource h) q (0-π/2) t)^2+
        (weakPointwiseSinMoment (cubicWeightedAngularSource h) q (0-π/2) t)^2)=_
  rw [←actual_global_sin_moment_eq_cos,actual_sin_quarter_phase_neg_cos]
  ring

theorem actual_cubic_dual_pair_weighted_summable {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ}
    (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (S : PhysicalCubicSourceAngularRegularity h):
    Summable (fun q:ℕ+=>(q.val:ℝ)^2*((∫t in Ioo (0:ℝ) 1,physicalCubicDualModeDensity h q.val 0 t)+
      ∫t in Ioo (0:ℝ) 1,physicalCubicDualModeDensity h q.val (0-π/2) t)) := by
  have A:=actual_source_angular_spectral_energy_summable S.1
  have R:=actual_source_angular_spectral_energy_summable S.2
  have H0:MemLp (cubicWeightedRadialSource h) 2 diskMeasure:=
    cubic_weighted_component_memLp H B0 D (physical_weighted_R_memLp H)
  have H1:MemLp (cubicWeightedAngularSource h) 2 diskMeasure:=
    cubic_weighted_component_memLp H B0 D (physical_weighted_A_memLp H)
  apply (A.add R).congr
  intro q
  change (q.val:ℝ)^2*(∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity (cubicWeightedRadialSource h) (q.val:ℤ) t)+
    (q.val:ℝ)^2*(∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity (cubicWeightedAngularSource h) (q.val:ℤ) t)=_
  rw [←mul_add,←integral_add (actual_physical_signed_density_integrable H0 _) (actual_physical_signed_density_integrable H1 _),
    ←integral_add (actual_cubic_source_dual_density_integrable H B0 D q.val 0)
      (actual_cubic_source_dual_density_integrable H B0 D q.val (0-π/2))]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  exact (actual_cubic_dual_pair_signed_density h q.val T).symm

theorem actual_cubic_output_pair_weighted_summable {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (H : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (S : PhysicalCubicSourceAngularRegularity (infiniteClosedGraph n α j))
    (cs sn : ℕ+→ℝ→ℝ)
    (V : let H0:=infinite_closed_graph_physical H.smooth α O
      let P:=infinite_closed_graph_circle_periodic n α j
      let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
        (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
      let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
      let U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
      let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
      ∀q:ℕ+,PhysicalMeasuredClosedMode q.val (infiniteCubicModeSource n α j q.val 0) z u 0 (cs q))
    (W : let H0:=infinite_closed_graph_physical H.smooth α O
      let P:=infinite_closed_graph_circle_periodic n α j
      let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
        (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
      let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
      let U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
      let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
      ∀q:ℕ+,PhysicalMeasuredClosedMode q.val (infiniteCubicModeSource n α j q.val (0-π/2)) z u (0-π/2) (sn q)):
    Summable (fun q:ℕ+=>(q.val:ℝ)^2*(actualModeEnergy q.val (cs q)+actualModeEnergy q.val (sn q))) := by
  dsimp only at V W
  have H0:=infinite_closed_graph_physical H.smooth α O
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  have K:=actual_cubic_dual_pair_weighted_summable H0 B (fun x X=>actual_infinite_quad_uniform_bound H α X) S
  apply Summable.of_nonneg_of_le (fun q=>mul_nonneg (sq_nonneg _)
    (add_nonneg (actual_mode_energy_nonneg (V q).physical) (actual_mode_energy_nonneg (W q).physical))) _ K
  intro q
  exact mul_le_mul_of_nonneg_left
    (add_le_add (actual_cubic_positive_mode_dual_energy_bound H α O q.val q.pos 0 (V q))
      (actual_cubic_positive_mode_dual_energy_bound H α O q.val q.pos (0-π/2) (W q))) (sq_nonneg _)

#print axioms actual_cubic_output_pair_weighted_summable
end AdS4CFT3.DiskQES.Angular
