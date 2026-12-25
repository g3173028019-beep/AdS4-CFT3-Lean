import AdS4CFT3.DiskQESCovariantPhysicalCutLineDifference
import AdS4CFT3.DiskQESAngularPhysicalRadialHardy

/-! # Zero-energy physical spatial tests do not alter the actual cut area

The genuine physical Hardy estimate and positive radial/angular
weights show a physical test of zero total quadratic energy
has zero height and both physical derivatives almost everywhere.
Hence even the moving physical-z retention and exact covariant
area remain unchanged on the entire spatial test line, for
any fixed temporal weak gradient. This handles the degenerate
test direction separately from positive-Hessian arguments.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem physical_zero_quad_graph_ae_zero {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g)
    (Q : graphQuadValue g=0):
    measuredGraphHeight g=ᵐ[diskMeasure] 0 ∧ measuredGraphR g=ᵐ[diskMeasure] 0 ∧ measuredGraphA g=ᵐ[diskMeasure] 0 := by
  have H:=physical_graph_height_l2_jacobi_bound G
  have IH:Integrable (fun x=>(measuredGraphHeight g x)^2) diskMeasure:=(physical_graph_height_memLp G).integrable_sq
  have NH:0≤ᵐ[diskMeasure] (fun x=>(measuredGraphHeight g x)^2):=ae_of_all _ fun _=>sq_nonneg _
  have H0:(∫x,(measuredGraphHeight g x)^2 ∂diskMeasure)=0:=le_antisymm (by rw [Q,mul_zero] at H;exact H) (integral_nonneg_of_ae NH)
  have HQ:(fun x=>(measuredGraphHeight g x)^2)=ᵐ[diskMeasure] 0:=(integral_eq_zero_iff_of_nonneg_ae NH IH).mp H0
  have NQ:0≤ᵐ[diskMeasure] (fullQuad (measuredGraphR g) (measuredGraphA g)):=by
    filter_upwards [ae_actual_depth] with x X
    exact quadratic_nonneg (Ioo_subset_Icc_self X) _ _
  have ZQ:fullQuad (measuredGraphR g) (measuredGraphA g)=ᵐ[diskMeasure] 0:=
    (integral_eq_zero_iff_of_nonneg_ae NQ G.finiteQuad).mp Q
  refine ⟨?_,?_,?_⟩
  · filter_upwards [HQ] with x X
    exact sq_eq_zero_iff.mp X
  · filter_upwards [ZQ,ae_actual_depth] with x E X
    have R:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
    have A:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
    change (radialWeight x.1*(measuredGraphR g x)^2+angularWeight x.1*(measuredGraphA g x)^2)/2=0 at E
    have E0:radialWeight x.1*(measuredGraphR g x)^2=0:=by
      nlinarith only [E,mul_nonneg R.le (sq_nonneg (measuredGraphR g x)),mul_nonneg A.le (sq_nonneg (measuredGraphA g x))]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp E0).resolve_left R.ne')
  · filter_upwards [ZQ,ae_actual_depth] with x E X
    have R:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
    have A:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
    change (radialWeight x.1*(measuredGraphR g x)^2+angularWeight x.1*(measuredGraphA g x)^2)/2=0 at E
    have E0:angularWeight x.1*(measuredGraphA g x)^2=0:=by
      nlinarith only [E,mul_nonneg R.le (sq_nonneg (measuredGraphR g x)),mul_nonneg A.le (sq_nonneg (measuredGraphA g x))]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp E0).resolve_left A.ne')

theorem covariant_zero_physical_spatial_test_cut_eq {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (G : PhysicalFiniteGraph (compactChartGraph ψ))
    (Q : graphQuadValue (compactChartGraph ψ)=0) (u : DiskEnergyHilbert) (p s : ℝ):
    weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s) u=
      weakTemporalCovariantCutArea p h u := by
  obtain ⟨ZH,ZR,ZA⟩:=physical_zero_quad_graph_ae_zero G Q
  obtain ⟨R,A⟩:=actual_covariant_spatial_line_derivatives H C s
  have E:(weakTemporalPhysicalCutDensity p (physicalCovariantSpatialLine h ψ s) u)=ᵐ[diskMeasure]
      weakTemporalPhysicalCutDensity p h u := by
    filter_upwards [ZH,ZR,ZA,R,A] with x H0 R0 A0 R1 A1
    change ψ x=0 at H0
    unfold measuredGraphR at R0
    unfold measuredGraphA at A0
    rw [compact_chart_radial_eq C] at R0
    rw [compact_chart_angular_eq C] at A0
    change compactChartPartialR ψ x=0 at R0
    change compactChartPartialA ψ x=0 at A0
    have E0:measuredGraphHeight (physicalCovariantSpatialLine h ψ s) x=measuredGraphHeight h x:=by
      change measuredGraphHeight h x+s*ψ x=_
      rw [H0,mul_zero,add_zero]
    have E1:weakTemporalCovariantAreaDensity (physicalCovariantSpatialLine h ψ s) u x=
      weakTemporalCovariantAreaDensity h u x:=by
      unfold weakTemporalCovariantAreaDensity weakTemporalDeterminant
      simp only [E0,R1,A1,R0,A0,mul_zero,add_zero]
    have E2:x∈fullRetained p (measuredGraphHeight (physicalCovariantSpatialLine h ψ s)) ↔
      x∈fullRetained p (measuredGraphHeight h):=by
      unfold fullRetained
      change (p*exp (-measuredGraphHeight (physicalCovariantSpatialLine h ψ s) x)≤x.1)↔_
      rw [E0]
      rfl
    unfold weakTemporalPhysicalCutDensity
    by_cases V:x∈fullRetained p (measuredGraphHeight h)
    · rw [indicator_of_mem V,indicator_of_mem (E2.mpr V),E1]
    · rw [indicator_of_notMem V,indicator_of_notMem (fun K=>V (E2.mp K))]
  have J:=integral_congr_ae E
  unfold weakTemporalPhysicalCutDensity at J
  rw [integral_indicator,integral_indicator] at J
  · exact J
  · exact full_retained_measurable p H.measuredHeight
  · exact full_retained_measurable p (by
      unfold physicalCovariantSpatialLine sumPhysicalGraph scalePhysicalGraph measuredGraphHeight
      exact H.measuredHeight.add (C.continuous.measurable.const_mul s))

#print axioms covariant_zero_physical_spatial_test_cut_eq
end AdS4CFT3.DiskQES.Covariant
