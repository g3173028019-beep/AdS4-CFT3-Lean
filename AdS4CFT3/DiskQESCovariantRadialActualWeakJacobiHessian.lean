import AdS4CFT3.DiskQESCovariantActualWeakNormalEmbedding
import AdS4CFT3.DiskQESCovariantRadialWeakJacobiReciprocity

/-! # True compact two-normal area Hessian in the physical weak space

Every actual compact C² periodic spatial and time test
embeds as its literal physical energy pair. The unflipped
weak Hessian quadratic form then equals the actual compact
collar second derivative of the original nonlinear area.
This connects the linearized inverse to the underlying
geometrical variational problem rather than merely
a bounded formal coefficient matrix.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.actualJacobiPair {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {g k:ℝ→ℝ→ℝ}
    (G:PhysicalFiniteGraph g) (Q:CirclePeriodicGraph g) (K:PhysicalFiniteGraph k) (R:CirclePeriodicGraph k):
    SmallRadialWeakNormal S :=
  actualWeakNormalPair S.finite_graphs.1 S.finite_graphs.2.2.1 G Q K R

theorem SmallActualCovariantRadialSolution.actual_jacobi_density {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {g k:ℝ→ℝ→ℝ}
    (G:PhysicalFiniteGraph g) (Q:CirclePeriodicGraph g) (K:PhysicalFiniteGraph k) (R:CirclePeriodicGraph k):
    ∀ᵐx ∂diskMeasure,
      radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
        (radialClosedHeightExtension S.timeSlope x.1)
        (S.jacobiPointJet (S.actualJacobiPair G Q K R) x) (S.jacobiPointJet (S.actualJacobiPair G Q K R) x)=
      covariantNormalSecondVariationDensity x.1 (S.height x.1)
        (radialClosedHeightExtension S.spaceSlope x.1) 0 (radialClosedHeightExtension S.timeSlope x.1) 0
        (measuredGraphHeight g x) (measuredGraphR g x) (measuredGraphA g x) (measuredGraphR k x) (measuredGraphA k x) := by
  filter_upwards [ae_actual_depth,actual_weak_normal_pair_components S.finite_graphs.1 S.finite_graphs.2.2.1 G Q K R] with x X E
  change S.jacobiPointJet (S.actualJacobiPair G Q K R) x=actualScaledNormalJet g k x at E
  rw [E]
  exact actual_scaled_normal_hessian_density X _ _ _

theorem SmallActualCovariantRadialSolution.actual_compact_chart_hessian_eq {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ χ:ℝ×ℝ→ℝ}
    (Cψ:ContDiff ℝ 2 ψ) (Cχ:ContDiff ℝ 2 χ) (x:ℝ×ℝ):
    covariantChartLineHessian S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ χ (0,x)=
      covariantNormalSecondVariationDensity x.1 (S.height x.1)
        (radialClosedHeightExtension S.spaceSlope x.1) 0 (radialClosedHeightExtension S.timeSlope x.1) 0
        (measuredGraphHeight (compactChartGraph ψ) x) (measuredGraphR (compactChartGraph ψ) x)
        (measuredGraphA (compactChartGraph ψ) x) (measuredGraphR (compactChartGraph χ) x) (measuredGraphA (compactChartGraph χ) x):=by
  unfold covariantChartLineHessian covariantVariedChart SmallActualCovariantRadialSolution.heightChart
    SmallActualCovariantRadialSolution.spatialSlopeChart SmallActualCovariantRadialSolution.temporalSlopeChart
    radialChart measuredGraphHeight measuredGraphR measuredGraphA
  rw [compact_chart_radial_eq Cψ,compact_chart_angular_eq Cψ,
    compact_chart_radial_eq Cχ,compact_chart_angular_eq Cχ]
  simp [compactChartGraph]

theorem SmallActualCovariantRadialSolution.actual_compact_chart_hessian_outside {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ χ:ℝ×ℝ→ℝ} {a b:ℝ}
    (Cψ:ContDiff ℝ 2 ψ) (Cχ:ContDiff ℝ 2 χ)
    (Zψ:∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) (Zχ:∀x:ℝ×ℝ,x.1∉Icc a b→χ x=0)
    {x:ℝ×ℝ} (X:x.1∉Icc a b):
    covariantChartLineHessian S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ χ (0,x)=0:=by
  rw [S.actual_compact_chart_hessian_eq Cψ Cχ]
  obtain ⟨P,Q⟩:=compact_chart_derivatives_outside Zψ (φ:=x.2) X
  obtain ⟨U,V⟩:=compact_chart_derivatives_outside Zχ (φ:=x.2) X
  unfold measuredGraphHeight measuredGraphR measuredGraphA
  rw [P,Q,U,V]
  change covariantNormalSecondVariationDensity x.1 _ _ 0 _ 0 (ψ x) 0 0 0 0=0
  rw [Zψ x X]
  unfold covariantNormalSecondVariationDensity covariantDetFirstHalf covariantDetSecondHalf
    normalTemporalMixSecondHalf normalTemporalMixFirst normalMinorFirst normalMinorSecondHalf K minor
  simp

theorem SmallActualCovariantRadialSolution.actual_compact_weak_jacobi_hessian {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ χ:ℝ×ℝ→ℝ} {a b:ℝ}
    (Cψ:ContDiff ℝ 2 ψ) (Cχ:ContDiff ℝ 2 χ)
    (P:CirclePeriodicGraph (compactChartGraph ψ)) (Q:CirclePeriodicGraph (compactChartGraph χ))
    (A:0<a) (B:b<1)
    (Zψ:∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) (Zχ:∀x:ℝ×ℝ,x.1∉Icc a b→χ x=0):
    let u:=S.actualJacobiPair (compact_chart_trial_physical Cψ P A B Zψ) P
      (compact_chart_trial_physical Cχ Q A B Zχ) Q
    HasDerivAt (deriv (fun s=>∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
      covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ χ (s,x) ∂diskMeasure))
      (S.physicalJacobiPair u u) 0 := by
  dsimp only
  let u:=S.actualJacobiPair (compact_chart_trial_physical Cψ P A B Zψ) P
      (compact_chart_trial_physical Cχ Q A B Zχ) Q
  let j:=fun x=>covariantChartLineHessian S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ χ (0,x)
  let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
  have HK:MeasurableSet K:=(isCompact_Icc.prod isCompact_Icc).measurableSet
  obtain ⟨CH,CP,CR,D⟩:=S.chart_smooth_data
  obtain ⟨_,E,_⟩:=actual_covariant_compact_chart_second_derivative (Q:=0) (A:=0)
    CH CP continuous_const CR continuous_const Cψ Cχ A B D
  change HasDerivAt _ (∫x in K,j x ∂diskMeasure) 0 at E
  have J:(∫x in K,j x ∂diskMeasure)=S.physicalJacobiPair u u:=by
    rw [←integral_indicator HK]
    unfold SmallActualCovariantRadialSolution.physicalJacobiPair
    apply integral_congr_ae
    filter_upwards [ae_actual_angular_chart,
      S.actual_jacobi_density (compact_chart_trial_physical Cψ P A B Zψ) P
        (compact_chart_trial_physical Cχ Q A B Zχ) Q] with x X R
    change radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
        (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet u x) (S.jacobiPointJet u x)=_ at R
    rw [R,←S.actual_compact_chart_hessian_eq Cψ Cχ]
    by_cases Y:x∈K
    · rw [indicator_of_mem Y]
    · rw [indicator_of_notMem Y]
      exact (S.actual_compact_chart_hessian_outside Cψ Cχ Zψ Zχ
        (fun W=>Y ⟨W,Ioc_subset_Icc_self X⟩)).symm
  rwa [J] at E

#print axioms SmallActualCovariantRadialSolution.actual_compact_weak_jacobi_hessian
end AdS4CFT3.DiskQES.Covariant
