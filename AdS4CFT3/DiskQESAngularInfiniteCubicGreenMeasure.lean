import AdS4CFT3.DiskQESAngularInfiniteCubicGreenSlices
import AdS4CFT3.DiskQESAngularInfiniteCompactGreenMeasure

/-!
# Physical integrability of the complete true cubic Green current

The noncompact geometric cubic force is not an arbitrary
supplied compact source. The true cubic multiplier is
uniformly bounded by the already proved physical leading
energy envelope, making its two current works globally
integrable against every finite-energy physical trial.
The true source divergence times a test is integrable on
every compact physical strip by its actual local continuity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem physical_cubic_radial_work_integrable {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B):
    Integrable (fun x=>physicalCubicRadialCurrent h x.1 x.2*graphRadial g x.1 x.2) diskMeasure := by
  have I:=physical_radial_cross_integrable H G
  have M:=cubic_weak_multiplier_measurable H
  apply (I.norm.const_mul B).mono'
  · exact ((M.aestronglyMeasurable.mul I.aestronglyMeasurable).congr (ae_of_all _ fun x=>by unfold physicalCubicRadialCurrent;simp only [Pi.mul_apply];ring))
  · filter_upwards [ae_actual_depth] with x T
    have L:=cubic_weak_multiplier_bound D T
    unfold physicalCubicRadialCurrent
    rw [mul_assoc,norm_mul,Real.norm_of_nonneg L.1]
    exact mul_le_mul_of_nonneg_right L.2 (norm_nonneg _)

theorem physical_cubic_angular_work_integrable {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B):
    Integrable (fun x=>physicalCubicAngularCurrent h x.1 x.2*graphAngular g x.1 x.2) diskMeasure := by
  have I:=physical_angular_cross_integrable H G
  have M:=cubic_weak_multiplier_measurable H
  apply (I.norm.const_mul B).mono'
  · exact ((M.aestronglyMeasurable.mul I.aestronglyMeasurable).congr (ae_of_all _ fun x=>by unfold physicalCubicAngularCurrent;simp only [Pi.mul_apply];ring))
  · filter_upwards [ae_actual_depth] with x T
    have L:=cubic_weak_multiplier_bound D T
    unfold physicalCubicAngularCurrent
    rw [mul_assoc,norm_mul,Real.norm_of_nonneg L.1]
    exact mul_le_mul_of_nonneg_right L.2 (norm_nonneg _)

theorem infinite_compact_cubic_green_integrability {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1):
    Integrable (fun x=>infiniteCubicRadialGreenDensity n α j g x.1 x.2) (compactGreenMeasure r s) ∧
    Integrable (fun x=>infiniteCubicAngularGreenDensity n α j g x.1 x.2) (compactGreenMeasure r s) := by
  have P:=infinite_closed_graph_physical H.smooth α O
  let d:=(s+1)/2
  have SD:s<d:=by dsimp [d];linarith only [S]
  have D:d<1:=by dsimp [d];linarith only [S]
  have ⟨U,V⟩:=actual_infinite_cubic_source_continuous_on_strip H.smooth α R RS.le SD D
  have A:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  have E:Icc r s ×ˢ Icc (0:ℝ) (2*π)⊆Icc r s ×ˢ univ:=fun x X=>⟨X.1,mem_univ _⟩
  have L:=compact_green_measure_le R S
  exact ⟨(compact_continuous_times_physical_height R S (U.mono E) G).add
      ((physical_cubic_radial_work_integrable P G A (fun x X=>actual_infinite_quad_uniform_bound H α X)).mono_measure L),
    (compact_continuous_times_physical_height R S (V.mono E) G).add
      ((physical_cubic_angular_work_integrable P G A (fun x X=>actual_infinite_quad_uniform_bound H α X)).mono_measure L)⟩

#print axioms infinite_compact_cubic_green_integrability
end AdS4CFT3.DiskQES.Angular
