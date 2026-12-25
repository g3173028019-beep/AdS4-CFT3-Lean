import AdS4CFT3.DiskQESCovariantRadialSmallCutTransfer

/-! # Small-source actual physical-z spatial local minimum on nonzero lines

For every nonzero compact periodic physical spatial test,
the exact small coupled solution has a true spatial local
minimum at fixed actual time graph for every sufficiently
small physical-z regulator. Compact collar retention and the
exact moving-cut difference transfer the already verified
finite collar local inequality. This statement retains the
actual regulator and the real affine state work.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.actual_physical_cut_spatial_local_min {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (C : ContDiff ℝ 2 ψ) (P : CirclePeriodicGraph (compactChartGraph ψ))
    (A : 0<a) (B : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0)
    (Q : 0<graphQuadValue (compactChartGraph ψ)):
    ∃p0>0,∀p∈Ioo (0:ℝ) p0,
      IsLocalMin (fun s=>measuredTemporalCovariantCutArea p
        (physicalCovariantSpatialLine S.spatialGraph ψ s) S.temporalGraph+
        s*(∫x,radialClosedHeightExtension Fs x.1*ψ x ∂diskMeasure)) 0 := by
  obtain ⟨CH,_,_,_⟩:=S.chart_smooth_data
  have R:measuredGraphHeight S.spatialGraph=ᵐ[diskMeasure] S.heightChart:=ae_of_all _ fun _=>rfl
  obtain ⟨p0,p0pos,E⟩:=covariant_uniform_compact_collar_retained CH C.continuous R A (by norm_num : 0<(1:ℝ))
    (b:=b)
  refine ⟨p0,p0pos,?_⟩
  intro p W
  have L:=S.compact_spatial_line_local_min C P A B Z Q
  have L0:∀ᶠs in 𝓝 (0:ℝ),
      (∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
        covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x) ∂diskMeasure)≤
      (∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
        covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (s,x) ∂diskMeasure)+
        s*(∫x,radialClosedHeightExtension Fs x.1*ψ x ∂diskMeasure):=by
    change ∀ᶠs in 𝓝 (0:ℝ),
      (∫x in Icc a b×ˢIcc (0:ℝ) (2*π),covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x) ∂diskMeasure)+
      0*(∫x,radialClosedHeightExtension Fs x.1*ψ x ∂diskMeasure)≤
      (∫x in Icc a b×ˢIcc (0:ℝ) (2*π),covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (s,x) ∂diskMeasure)+
      s*(∫x,radialClosedHeightExtension Fs x.1*ψ x ∂diskMeasure) at L
    rwa [zero_mul,add_zero] at L
  have D0:∀s∈Icc (-(1:ℝ)) 1,
      measuredTemporalCovariantCutArea p (physicalCovariantSpatialLine S.spatialGraph ψ s) S.temporalGraph-
        measuredTemporalCovariantCutArea p S.spatialGraph S.temporalGraph=
      (∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
        covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (s,x) ∂diskMeasure)-
      ∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
        covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x) ∂diskMeasure := by
    intro s U
    have L1:=S.cut_difference_integral C A B W.1 Z (E s U p W)
    dsimp only at L1
    rwa [actual_temporal_physical_graph_cut_area_eq_weak S.finite_graphs.2.1,
      actual_temporal_physical_graph_cut_area_eq_weak S.finite_graphs.2.1] at L1
  have base:physicalCovariantSpatialLine S.spatialGraph ψ 0=S.spatialGraph:=by
    funext t φ
    unfold physicalCovariantSpatialLine sumPhysicalGraph scalePhysicalGraph
    ring
  filter_upwards [Icc_mem_nhds (by norm_num : -(1:ℝ)<0) (by norm_num : (0:ℝ)<1),L0] with s U L1
  change measuredTemporalCovariantCutArea p (physicalCovariantSpatialLine S.spatialGraph ψ 0) S.temporalGraph+
    0*(∫x,radialClosedHeightExtension Fs x.1*ψ x ∂diskMeasure)≤_
  rw [base,zero_mul,add_zero]
  linarith only [D0 s U,L1]

#print axioms SmallActualCovariantRadialSolution.actual_physical_cut_spatial_local_min
end AdS4CFT3.DiskQES.Covariant
