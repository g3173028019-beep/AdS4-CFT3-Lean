import AdS4CFT3.DiskQESCovariantRadialSmallActualSaddle
import AdS4CFT3.DiskQESCovariantCompactSpatialScaledBound

/-! # Strict causal feasibility of the same time graph on nearby spatial lines

The constructed small physical time profile remains strictly
spacelike for every sufficiently small compact periodic spatial
line variation, including nonradial ones. Positivity is uniform
on the compact actual collar and unchanged outside support.
Each such varied physical spatial graph has actual finite
scaled slope/redshift bounds, so the complete weak temporal
optimization domain is nonempty and the old time graph is a
genuinely admissible competitor there.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.actual_spatial_line_det_rep {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (s : ℝ):
    (fun x=>determinant x.1 (measuredGraphHeight (physicalCovariantSpatialLine S.spatialGraph ψ s) x)
      (measuredGraphR (physicalCovariantSpatialLine S.spatialGraph ψ s) x)
      (measuredGraphA (physicalCovariantSpatialLine S.spatialGraph ψ s) x)
      (measuredGraphR S.temporalGraph x) (measuredGraphA S.temporalGraph x))=ᵐ[diskMeasure]
      (fun x=>covariantChartLineDeterminant S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (s,x)) := by
  obtain ⟨P,Q⟩:=actual_covariant_spatial_line_derivatives S.finite_graphs.1 C s
  filter_upwards [P,Q,ae_actual_depth] with x P0 Q0 X
  obtain ⟨P1,Q1,R1,A1⟩:=S.physical_jets X x.2
  unfold covariantChartLineDeterminant covariantVariedChart
  rw [P0,Q0]
  unfold measuredGraphR measuredGraphA
  rw [P1,Q1,R1,A1,(S.height_derivatives X).1.deriv,(S.height_derivatives X).2.deriv]
  have ZR:compactChartPartialR (0:ℝ×ℝ→ℝ) x=0:=by unfold compactChartPartialR;simp
  have ZA:compactChartPartialA (0:ℝ×ℝ→ℝ) x=0:=by unfold compactChartPartialA;simp
  unfold SmallActualCovariantRadialSolution.heightChart SmallActualCovariantRadialSolution.spatialSlopeChart
    SmallActualCovariantRadialSolution.temporalSlopeChart radialChart
  simp only [Pi.zero_apply,ZR,ZA,zero_mul,mul_zero,add_zero,zero_add]
  rfl

theorem SmallActualCovariantRadialSolution.same_time_nearby_spatial_strict_feasible {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    ∃δ>0,∀s∈Icc (-δ) δ,
      ∀ᵐx ∂diskMeasure,0<determinant x.1 (measuredGraphHeight (physicalCovariantSpatialLine S.spatialGraph ψ s) x)
        (measuredGraphR (physicalCovariantSpatialLine S.spatialGraph ψ s) x)
        (measuredGraphA (physicalCovariantSpatialLine S.spatialGraph ψ s) x)
        (measuredGraphR S.temporalGraph x) (measuredGraphA S.temporalGraph x) := by
  obtain ⟨CH,CP,CR,D⟩:=S.chart_smooth_data
  let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
  let O:={z:ℝ×(ℝ×ℝ)|z.2.1∈Ioo (0:ℝ) 1}
  have HK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have HO:IsOpen O:=isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)
  have T:∀x∈K,x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨A.trans_le X.1.1,X.1.2.trans_lt B⟩
  have CD:∀z∈O,ContinuousAt (covariantChartLineDeterminant S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0) z:=
    fun _ X=>covariant_chart_line_det_continuousAt CH CP continuous_const CR continuous_const C contDiff_const X
  have D0:∀x∈K,(0,x)∈O ∧ 0<covariantChartLineDeterminant S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x):=
    fun x X=>⟨T x X,by rw [covariant_chart_line_zero_det];exact D x (T x X)⟩
  obtain ⟨δ,δ0,V⟩:=covariant_compact_positive_parameter_strip HK HO CD D0
  refine ⟨δ,δ0,?_⟩
  intro s W
  filter_upwards [S.actual_spatial_line_det_rep C s,ae_actual_depth,ae_actual_angular_chart] with x E X Y
  rw [E]
  by_cases H:x∈K
  · exact (V s W x H).2
  · have Z0:∀x:ℝ×ℝ,x.1∉Icc a b→(0:ℝ×ℝ→ℝ) x=0:=fun _ _=>rfl
    have H0: x.1∉Icc a b:=fun U=>H ⟨U,Ioc_subset_Icc_self Y⟩
    have J:covariantChartLineDeterminant S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (s,x)=
      regularTemporalDeterminant S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 x:=
      (actual_covariant_chart_line_outside_support (χ:=0) C contDiff_const Z Z0 H0 _ _ _ _ _ s).1
    rw [J]
    exact D x X

theorem SmallActualCovariantRadialSolution.same_time_nearby_spatial_weak_feasible {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    ∀ᶠs in 𝓝 (0:ℝ),temporalGraphSpacelike (physicalCovariantSpatialLine S.spatialGraph ψ s) S.temporalGraph := by
  obtain ⟨δ,δ0,D⟩:=S.same_time_nearby_spatial_strict_feasible C A B Z
  filter_upwards [Icc_mem_nhds (neg_neg_of_pos δ0) δ0] with s W
  exact (D s W).mono fun _ X=>X.le

#print axioms SmallActualCovariantRadialSolution.same_time_nearby_spatial_weak_feasible
end AdS4CFT3.DiskQES.Covariant
