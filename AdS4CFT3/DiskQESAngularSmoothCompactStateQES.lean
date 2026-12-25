import AdS4CFT3.DiskQESAngularActualCompactCurrentQES

/-!
# Inverse-designed actual nonradial state for any supplied smooth compact physical graph
Every explicitly supplied C² periodic chart graph with
radial support strictly inside the disk determines an
actual measured affine state through the divergence of
its true two-component nonlinear area current. The
actual original graph then solves the complete periodic
weak QES residual and is a global minimum for that
supplied convex state. This is an explicit manufactured
state model, useful for genuinely nonradial exact
solutions and validating the full variational
normalization, not a result for arbitrary independent
unknown quantum-state sources.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem smooth_compact_graph_momenta_match {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (t : ℝ) (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    radialMomentum t (graphRadial (compactChartGraph ψ) t φ) (graphAngular (compactChartGraph ψ) t φ)=
      smoothCompactRadialCurrent ψ t φ ∧
    angularMomentum t (graphRadial (compactChartGraph ψ) t φ) (graphAngular (compactChartGraph ψ) t φ)=
      smoothCompactAngularCurrent ψ t φ := by
  rw [compact_chart_radial_eq C,compact_chart_angular_eq C]
  unfold smoothCompactRadialCurrent smoothCompactAngularCurrent smoothCompactRadialMomentum smoothCompactAngularMomentum
  rw [if_pos T,if_pos T]
  exact ⟨rfl,rfl⟩

theorem actual_smooth_compact_graph_manufactured_state_qes {ψ : ℝ×ℝ→ℝ}
    (C : ContDiff ℝ 2 ψ) (P : CirclePeriodicGraph (compactChartGraph ψ))
    {a₀ b₀ a b eps : ℝ} (A : 0<a) (L : a<a₀) (B : b<1) (R : b₀<b) (O : a<b)
    (K : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→ψ x=0) (E : 0<eps):
    let H:=compact_chart_trial_physical C P (A.trans L) (R.trans B) K
    let S:=smooth_compact_physical_current_model C P A L B R O K
    let u:=periodicLeadingVector H P
    exactPeriodicQESResidual H P u (actualCompactCurrentStateForce S eps) eps=0 ∧
    ∀v:periodicPhysicalClosure H P,
      actualExactWeakGeneralizedEntropy H P (actualCompactCurrentStateEntropy S eps) u eps≤
        actualExactWeakGeneralizedEntropy H P (actualCompactCurrentStateEntropy S eps) v eps := by
  dsimp only
  let H:=compact_chart_trial_physical C P (A.trans L) (R.trans B) K
  let S:=smooth_compact_physical_current_model C P A L B R O K
  exact ⟨actual_compact_current_qes_residual H P S E (smooth_compact_graph_momenta_match C),
    actual_compact_current_qes_global_minimum H P S E (smooth_compact_graph_momenta_match C)⟩

#print axioms actual_smooth_compact_graph_manufactured_state_qes
end AdS4CFT3.DiskQES.Angular
