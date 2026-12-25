import AdS4CFT3.DiskQESAngularInfiniteCubicStrongSourceWeakBridge
import AdS4CFT3.DiskQESAngularCompactChartTrial
import AdS4CFT3.DiskQESAngularWeakLocalSobolev

/-!
# Actual inhomogeneous Jacobi distribution equation with continuous source

The canonical completed periodic cubic correction obeys
the distributional equation with the actual continuous
cubic divergence on every compact interior radial strip
against arbitrary genuine C² two-dimensional periodic
compact support tests, not only separated Fourier trials.
Combined with actual reconstructed unweighted weak
derivatives and local finite L² bounds, this identifies the
true elliptic distribution equation in the open chart.
Strong regularity of the weak height would still require
an additional elliptic regularity theorem.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem compact_supported_full_integral_eq_strip {f : ℝ×ℝ→ℝ}
    {r s : ℝ} (R : 0<r) (S : s<1)
    (K : ∀x:ℝ×ℝ,x∉compactGreenStrip r s→f x=0):
    (∫x,f x ∂diskMeasure)=(∫x,f x ∂compactGreenMeasure r s) := by
  rw [compact_green_measure_restrict R S]
  have M:MeasurableSet (compactGreenStrip r s):=measurableSet_Ioc.prod MeasurableSet.univ
  rw [←integral_indicator M]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    by_cases X:x∈compactGreenStrip r s
    · rw [Set.indicator_of_mem X]
    · rw [Set.indicator_of_notMem X,K x X]

theorem actual_periodic_cubic_distribution_equation {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {ψ : ℝ×ℝ→ℝ} (E : ContDiff ℝ 2 ψ) (Per : CirclePeriodicGraph (compactChartGraph ψ))
    {a₀ b₀ r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1)
    (A : r<a₀) (B : b₀<s) (K : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→ψ x=0):
    let h:=infiniteClosedGraph n α j
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B0:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B0 (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let g:=compactChartGraph ψ
    (∫x,fullCross (measuredGraphR g) (measuredGraphA g) (weakUnweightedR u) (weakUnweightedA u) x ∂diskMeasure)+
      (∫x,infiniteCubicStrongSource n α j x*measuredGraphHeight g x ∂compactGreenMeasure r s)=0 := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H0:=infinite_closed_graph_physical H.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B0:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  let u:=periodicCubicWeakCorrection H0 P B0 (fun x X=>actual_infinite_quad_uniform_bound H α X)
  let g:=compactChartGraph ψ
  have G:=compact_chart_trial_physical E Per (R.trans A) (B.trans S) K
  have E0:∀φ,g r φ=0:=fun φ=>K (r,φ) (fun X=>not_lt_of_ge X.1 A)
  have E1:∀φ,g s φ=0:=fun φ=>K (s,φ) (fun X=>not_lt_of_ge X.2 B)
  have L:=infinite_compact_cubic_source_green H α O G Per R RS S E0 E1
  have V:=periodic_cubic_weak_equation_on_closure H0 P B0 (fun x X=>actual_infinite_quad_uniform_bound H α X)
    (periodic_gradient_mem H0 P G Per)
  rw [cubic_energy_source_pair_exact H0 G B0 (fun x X=>actual_infinite_quad_uniform_bound H α X),real_inner_comm,
    ←weak_unweighted_cross_actual_graph G u] at V
  change _=∫x,cubicGraphWeakDensity h g x ∂diskMeasure at V
  have Z:(∫x,cubicGraphWeakDensity h g x ∂diskMeasure)=(∫x,cubicGraphWeakDensity h g x ∂compactGreenMeasure r s):=by
    apply compact_supported_full_integral_eq_strip R S
    intro x X
    have T:x.1∉Icc a₀ b₀:=fun Y=>X ⟨⟨A.trans_le Y.1,(Y.2.trans_lt B).le⟩,mem_univ _⟩
    have ⟨J1,J2⟩:=compact_chart_derivatives_outside (φ:=x.2) K T
    unfold cubicGraphWeakDensity fullCross crossDensity measuredGraphR measuredGraphA
    rw [J1,J2,mul_zero,mul_zero,add_zero,mul_zero]
  rw [Z] at V
  linarith only [L,V]

#print axioms actual_periodic_cubic_distribution_equation
end AdS4CFT3.DiskQES.Angular
