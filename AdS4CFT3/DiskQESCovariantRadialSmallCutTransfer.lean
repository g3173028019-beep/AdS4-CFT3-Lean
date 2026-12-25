import AdS4CFT3.DiskQESCovariantRadialSmallLocalSpatial
import AdS4CFT3.DiskQESCovariantPhysicalCutLineIntegral
import AdS4CFT3.DiskQESCovariantActualTemporalGraphMaximum

/-! # Actual physical-z cutoff transfer for the low-regularity radial solution

The small-source construction only assumed continuous radial
state forces and obtained actual differentiable graph slopes.
It does not silently acquire a joint C³ chart extension.
The exact chart/cut density identification is proved from
its actual physical derivative representatives instead.
A compact spatial test changes the genuine regulated area
only by the finite collar difference when the whole collar
is retained, including the true moving physical-z regulator.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem SmallActualCovariantRadialSolution.physical_cut_chart_area {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (s : ℝ):
    weakTemporalCovariantAreaDensity (physicalCovariantSpatialLine S.spatialGraph ψ s)
      (diskEnergyVector S.finite_graphs.2.1)=ᵐ[diskMeasure]
      fun x=>covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (s,x) := by
  obtain ⟨P,Q⟩:=actual_covariant_spatial_line_derivatives S.finite_graphs.1 C s
  obtain ⟨R,A⟩:=actual_weak_temporal_graph_derivatives S.finite_graphs.2.1
  filter_upwards [P,Q,R,A,ae_actual_depth] with x P0 Q0 R0 A0 X
  obtain ⟨P1,Q1,R1,A1⟩:=S.physical_jets X x.2
  have ZR:compactChartPartialR (0:ℝ×ℝ→ℝ) x=0:=by unfold compactChartPartialR;simp
  have ZA:compactChartPartialA (0:ℝ×ℝ→ℝ) x=0:=by unfold compactChartPartialA;simp
  unfold weakTemporalCovariantAreaDensity weakTemporalDeterminant covariantChartLineArea covariantVariedChart
  rw [P0,Q0,R0,A0]
  unfold measuredGraphR measuredGraphA
  rw [P1,Q1,R1,A1,(S.height_derivatives X).1.deriv,(S.height_derivatives X).2.deriv]
  unfold SmallActualCovariantRadialSolution.heightChart SmallActualCovariantRadialSolution.spatialSlopeChart
    SmallActualCovariantRadialSolution.temporalSlopeChart radialChart
  simp only [Pi.zero_apply,ZR,ZA,mul_zero,zero_add,add_zero]
  rfl

theorem SmallActualCovariantRadialSolution.base_cut_chart_area {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (ψ : ℝ×ℝ→ℝ):
    weakTemporalCovariantAreaDensity S.spatialGraph (diskEnergyVector S.finite_graphs.2.1)=ᵐ[diskMeasure]
      fun x=>covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x) := by
  obtain ⟨R,A⟩:=actual_weak_temporal_graph_derivatives S.finite_graphs.2.1
  filter_upwards [R,A,ae_actual_depth] with x R0 A0 X
  obtain ⟨P1,Q1,R1,A1⟩:=S.physical_jets X x.2
  unfold weakTemporalCovariantAreaDensity weakTemporalDeterminant covariantChartLineArea covariantVariedChart
  rw [R0,A0]
  unfold measuredGraphR measuredGraphA
  rw [P1,Q1,R1,A1,(S.height_derivatives X).1.deriv,(S.height_derivatives X).2.deriv]
  unfold SmallActualCovariantRadialSolution.heightChart SmallActualCovariantRadialSolution.spatialSlopeChart
    SmallActualCovariantRadialSolution.temporalSlopeChart radialChart
  simp only [Pi.zero_apply,zero_mul,add_zero]
  rfl

theorem SmallActualCovariantRadialSolution.cut_difference_density {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b p s : ℝ} (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0)
    (E : ∀ᵐx ∂diskMeasure,x∈Icc a b×ˢIcc (0:ℝ) (2*π)→
      x∈fullRetained p (measuredGraphHeight (physicalCovariantSpatialLine S.spatialGraph ψ s)) ∧
      x∈fullRetained p (measuredGraphHeight S.spatialGraph)):
    let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
    let u:=diskEnergyVector S.finite_graphs.2.1
    (fun x=>weakTemporalPhysicalCutDensity p (physicalCovariantSpatialLine S.spatialGraph ψ s) u x-
      weakTemporalPhysicalCutDensity p S.spatialGraph u x)=ᵐ[diskMeasure]
        K.indicator (fun x=>covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (s,x)-
          covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x)) := by
  dsimp only
  let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
  filter_upwards [E,S.physical_cut_chart_area C s,S.base_cut_chart_area ψ,ae_actual_angular_chart] with x X L B0 T
  by_cases V:x∈K
  · obtain ⟨Y,Z0⟩:=X V
    unfold weakTemporalPhysicalCutDensity
    rw [indicator_of_mem Y,indicator_of_mem Z0,indicator_of_mem V,L,B0]
  · have N:x.1∉Icc a b:=fun A=>V ⟨A,Ioc_subset_Icc_self T⟩
    have H1:measuredGraphHeight (physicalCovariantSpatialLine S.spatialGraph ψ s) x=measuredGraphHeight S.spatialGraph x:=by
      change measuredGraphHeight S.spatialGraph x+s*ψ x=measuredGraphHeight S.spatialGraph x
      rw [Z x N,mul_zero,add_zero]
    have F0:x∈fullRetained p (measuredGraphHeight (physicalCovariantSpatialLine S.spatialGraph ψ s)) ↔
      x∈fullRetained p (measuredGraphHeight S.spatialGraph):=by
      unfold fullRetained
      change (p*exp (-measuredGraphHeight (physicalCovariantSpatialLine S.spatialGraph ψ s) x)≤x.1)↔_
      rw [H1];rfl
    have A0:=(actual_covariant_chart_line_outside_support (χ:=0) C (contDiff_const : ContDiff ℝ 2 (0:ℝ×ℝ→ℝ))
      Z (fun _ _=>rfl) N S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 s).2
    change covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (s,x)=
      covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x) at A0
    rw [indicator_of_notMem V]
    unfold weakTemporalPhysicalCutDensity
    by_cases W:x∈fullRetained p (measuredGraphHeight S.spatialGraph)
    · rw [indicator_of_mem W,indicator_of_mem (F0.mpr W),L,B0,A0,sub_self]
    · rw [indicator_of_notMem W,indicator_of_notMem (fun K=>W (F0.mp K)),sub_self]

theorem SmallActualCovariantRadialSolution.cut_difference_integral {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b p s : ℝ} (A0 : 0<a) (B0 : b<1) (P0 : 0<p)
    (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0)
    (E : ∀ᵐx ∂diskMeasure,x∈Icc a b×ˢIcc (0:ℝ) (2*π)→
      x∈fullRetained p (measuredGraphHeight (physicalCovariantSpatialLine S.spatialGraph ψ s)) ∧
      x∈fullRetained p (measuredGraphHeight S.spatialGraph)):
    let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
    let u:=diskEnergyVector S.finite_graphs.2.1
    weakTemporalCovariantCutArea p (physicalCovariantSpatialLine S.spatialGraph ψ s) u-
      weakTemporalCovariantCutArea p S.spatialGraph u=
      (∫x in K,covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (s,x) ∂diskMeasure)-
      ∫x in K,covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x) ∂diskMeasure := by
  dsimp only
  let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
  let u:=diskEnergyVector S.finite_graphs.2.1
  obtain ⟨lo,hi,Bnd⟩:=actual_fixed_spatial_temporal_bounds S.finite_graphs.1 (by norm_num) S.spatial_scaled_slope
  have U:u∈weakTemporalSpacelikeDomain S.spatialGraph:=by
    filter_upwards [actual_temporal_physical_graph_det_rep (h:=S.spatialGraph) S.finite_graphs.2.1,ae_actual_depth] with x X T
    rw [X]
    exact (S.strict_physical_spacelike T x.2).le
  have KC:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨CH,CP,CR,D⟩:=S.chart_smooth_data
  have T:∀x∈K,x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨A0.trans_le X.1.1,X.1.2.trans_lt B0⟩
  let f:=fun x=>covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (s,x)
  let g:=fun x=>covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x)
  have LC (l : ℝ):ContinuousOn (fun x=>covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (l,x)) K:=by
    intro x X
    have L:=covariant_chart_line_area_continuousAt (Q:=0) (A:=0) (χ:=0) CH CP continuous_const CR continuous_const C contDiff_const
      (z:=(l,x)) (T x X)
    exact (L.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have I1:IntegrableOn f K diskMeasure:=(LC s).integrableOn_compact KC
  have I0:IntegrableOn g K diskMeasure:=(LC 0).integrableOn_compact KC
  have I:Integrable (K.indicator (fun x=>f x-g x)) diskMeasure:=
    (integrable_indicator_iff KC.measurableSet).mpr (I1.sub I0)
  have J:=actual_weak_temporal_cut_density_integrable Bnd U P0
  have L:=S.cut_difference_density C Z E
  have JJ:Integrable (weakTemporalPhysicalCutDensity p (physicalCovariantSpatialLine S.spatialGraph ψ s) u) diskMeasure:=by
    apply (I.add J).congr
    filter_upwards [L] with x X
    change K.indicator (fun x=>f x-g x) x+weakTemporalPhysicalCutDensity p S.spatialGraph u x=_
    change weakTemporalPhysicalCutDensity p (physicalCovariantSpatialLine S.spatialGraph ψ s) u x-
      weakTemporalPhysicalCutDensity p S.spatialGraph u x=K.indicator (fun x=>f x-g x) x at X
    linarith only [X]
  have E0:(∫x,weakTemporalPhysicalCutDensity p (physicalCovariantSpatialLine S.spatialGraph ψ s) u x ∂diskMeasure)-
    (∫x,weakTemporalPhysicalCutDensity p S.spatialGraph u x ∂diskMeasure)=
      (∫x in K,f x ∂diskMeasure)-(∫x in K,g x ∂diskMeasure):=by
    rw [←integral_sub JJ J]
    change (∫x,weakTemporalPhysicalCutDensity p (physicalCovariantSpatialLine S.spatialGraph ψ s) u x-
      weakTemporalPhysicalCutDensity p S.spatialGraph u x ∂diskMeasure)=_
    rw [integral_congr_ae L,integral_indicator KC.measurableSet,integral_sub I1 I0]
  unfold weakTemporalPhysicalCutDensity at E0
  rw [integral_indicator,integral_indicator] at E0
  · exact E0
  · exact full_retained_measurable p S.finite_graphs.1.measuredHeight
  · exact full_retained_measurable p (by
      unfold physicalCovariantSpatialLine sumPhysicalGraph scalePhysicalGraph measuredGraphHeight
      exact S.finite_graphs.1.measuredHeight.add (C.continuous.measurable.const_mul s))

#print axioms SmallActualCovariantRadialSolution.cut_difference_integral
end AdS4CFT3.DiskQES.Covariant
