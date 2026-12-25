import AdS4CFT3.DiskQESCovariantRadialSmallSpatialCompetitor
import AdS4CFT3.DiskQESCovariantPhysicalFiniteEntropy
import AdS4CFT3.DiskQESCovariantStaticTimeReflectionSaddle

/-! # True renormalized fixed-time local spatial minimum

The collar comparison supplies one common sufficiently small
physical-z cutoff strip for nearby compact spatial variations,
rather than interchanging unrelated local minima at each cutoff.
After holding the constructed actual time graph fixed, the
genuine two-normal finite entropy limit gives a local minimum
of the true renormalized entropy with both prescribed state
works. The time work is unchanged at that fixed temporal
graph; no fictitious cutoff independence of the raw areas is
assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.spatial_cut_order_uniform_eventually {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (C : ContDiff ℝ 2 ψ) (P : CirclePeriodicGraph (compactChartGraph ψ))
    (A : 0<a) (B : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    ∀ᶠs in 𝓝 (0:ℝ),∀ᶠp in 𝓝[>] (0:ℝ),
      measuredTemporalCovariantCutArea p S.spatialGraph S.temporalGraph≤
      measuredTemporalCovariantCutArea p (physicalCovariantSpatialLine S.spatialGraph ψ s) S.temporalGraph+
        s*(∫x,radialClosedHeightExtension Fs x.1*ψ x ∂diskMeasure) := by
  let G:=compact_chart_trial_physical C P A B Z
  have N:0≤graphQuadValue (compactChartGraph ψ):=by
    unfold graphQuadValue
    apply integral_nonneg_of_ae
    filter_upwards [ae_actual_depth] with x X
    exact quadratic_nonneg (Ioo_subset_Icc_self X) _ _
  by_cases Q:graphQuadValue (compactChartGraph ψ)=0
  · obtain ⟨ZH,_,_⟩:=physical_zero_quad_graph_ae_zero G Q
    have E:(∫x,radialClosedHeightExtension Fs x.1*ψ x ∂diskMeasure)=0:=by
      have Z0:(fun x:ℝ×ℝ=>radialClosedHeightExtension Fs x.1*ψ x)=ᵐ[diskMeasure] 0:=by
        filter_upwards [ZH] with x X
        change ψ x=0 at X
        rw [X,mul_zero]
        rfl
      rw [integral_congr_ae Z0];simp
    exact Eventually.of_forall fun s=>Eventually.of_forall fun p=>by
      rw [←actual_temporal_physical_graph_cut_area_eq_weak S.finite_graphs.2.1,
        ←actual_temporal_physical_graph_cut_area_eq_weak S.finite_graphs.2.1,
        covariant_zero_physical_spatial_test_cut_eq S.finite_graphs.1 C G Q _ p s,E,mul_zero,add_zero]
  · have Q0:0<graphQuadValue (compactChartGraph ψ):=lt_of_le_of_ne N (Ne.symm Q)
    obtain ⟨CH,_,_,_⟩:=S.chart_smooth_data
    have R:measuredGraphHeight S.spatialGraph=ᵐ[diskMeasure] S.heightChart:=ae_of_all _ fun _=>rfl
    obtain ⟨p0,p0pos,E⟩:=covariant_uniform_compact_collar_retained CH C.continuous R (b:=b) A (by norm_num : 0<(1:ℝ))
    have L:=S.compact_spatial_line_local_min C P A B Z Q0
    change ∀ᶠs in 𝓝 (0:ℝ),
      (∫x in Icc a b×ˢIcc (0:ℝ) (2*π),covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x) ∂diskMeasure)+
      0*(∫x,radialClosedHeightExtension Fs x.1*ψ x ∂diskMeasure)≤
      (∫x in Icc a b×ˢIcc (0:ℝ) (2*π),covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (s,x) ∂diskMeasure)+
      s*(∫x,radialClosedHeightExtension Fs x.1*ψ x ∂diskMeasure) at L
    rw [zero_mul,add_zero] at L
    filter_upwards [Icc_mem_nhds (by norm_num : -(1:ℝ)<0) (by norm_num : (0:ℝ)<1),L] with s W J
    filter_upwards [Ioo_mem_nhdsGT p0pos] with p V
    have D:=S.cut_difference_integral C A B V.1 Z (E s W p V)
    dsimp only at D
    rw [actual_temporal_physical_graph_cut_area_eq_weak S.finite_graphs.2.1,
      actual_temporal_physical_graph_cut_area_eq_weak S.finite_graphs.2.1] at D
    linarith only [J,D]

def SmallActualCovariantRadialSolution.fixedTimeFiniteScore {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (h : ℝ→ℝ→ℝ):ℝ:=
  actualPhysicalCovariantFinitePart h S.finite_graphs.2.1
    (radialChart (radialClosedHeightExtension Fs)) (-radialAffineDiskForce S.temporal_source_affine)

theorem SmallActualCovariantRadialSolution.fixed_time_finite_spatial_line_min {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (C : ContDiff ℝ 2 ψ) (P : CirclePeriodicGraph (compactChartGraph ψ))
    (A : 0<a) (B : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    ∀ᶠs in 𝓝 (0:ℝ),S.fixedTimeFiniteScore S.spatialGraph≤
      S.fixedTimeFiniteScore (physicalCovariantSpatialLine S.spatialGraph ψ s) := by
  let Fs0:=radialChart (radialClosedHeightExtension Fs)
  let Ft0:= -radialAffineDiskForce S.temporal_source_affine
  obtain ⟨lo,hi,Bnd⟩:=actual_fixed_spatial_temporal_bounds S.finite_graphs.1 (by norm_num) S.spatial_scaled_slope
  have V0:temporalGraphSpacelike S.spatialGraph S.temporalGraph:=by
    filter_upwards [ae_actual_depth] with x X
    exact (S.strict_physical_spacelike X x.2).le
  have L0:=actual_physical_covariant_finite_entropy_limit Bnd S.finite_graphs.2.2.1
    S.finite_graphs.2.1 S.finite_graphs.2.2.2 V0 Fs0 Ft0
  have E:=S.spatial_cut_order_uniform_eventually C P A B Z
  have V:=S.same_time_nearby_spatial_weak_feasible C A B Z
  filter_upwards [E,V] with s E1 V1
  obtain ⟨B1,lo1,hi1,Bnd1⟩:=actual_compact_spatial_line_fixed_temporal_bounds S.finite_graphs.1
    (by norm_num) S.spatial_scaled_slope C P A B Z s
  have P1:=actual_covariant_spatial_line_periodic S.finite_graphs.2.2.1 P s
  have L1:=actual_physical_covariant_finite_entropy_limit Bnd1 P1 S.finite_graphs.2.1 S.finite_graphs.2.2.2 V1 Fs0 Ft0
  apply le_of_tendsto_of_tendsto L0 L1
  have CF:Continuous Fs0:=(radial_closed_height_extension_continuous Fs).comp continuous_fst
  have Work:=actual_affine_compact_spatial_line_work S.finite_graphs.1 C P A B Z CF s
  filter_upwards [E1] with p E2
  unfold actualPhysicalCovariantRegulatedScore
  rw [Work]
  change measuredTemporalCovariantCutArea p S.spatialGraph S.temporalGraph-2*π/p+
      affineSourceValue Fs0 S.spatialGraph+inner ℝ Ft0 (diskPhysicalHeightL2 S.finite_graphs.2.1)≤
    measuredTemporalCovariantCutArea p (physicalCovariantSpatialLine S.spatialGraph ψ s) S.temporalGraph-2*π/p+
      (affineSourceValue Fs0 S.spatialGraph+s*(∫x,radialClosedHeightExtension Fs x.1*ψ x ∂diskMeasure))+
        inner ℝ Ft0 (diskPhysicalHeightL2 S.finite_graphs.2.1)
  linarith only [E2]

#print axioms SmallActualCovariantRadialSolution.fixed_time_finite_spatial_line_min
end AdS4CFT3.DiskQES.Covariant
