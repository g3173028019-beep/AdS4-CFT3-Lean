import AdS4CFT3.DiskQESCovariantPhysicalCutLineDifference

/-! # Actual regulated two-normal area derivative and finite relative difference

For a genuine compact physical two-normal line the exact
regulated area difference agrees with the changed chart collar
for all sufficiently small true physical-z regulators.
The actual covariant variation derivative is therefore
independent of such regulators and equals the explicit
two-normal first variation integral. This is a genuine
finite relative-area statement; no renormalization of
unrelated surfaces or unjustified UV exchange of limits.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem actual_covariant_compact_cut_line_integral_difference {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u : DiskEnergyHilbert} (U : u∈weakTemporalSpacelikeDomain h)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {ψ χ : ℝ×ℝ→ℝ} (Cψ : ContDiff ℝ 2 ψ) (Cχ : ContDiff ℝ 2 χ)
    (G : PhysicalFiniteGraph (compactChartGraph χ)) {a b p s : ℝ} (A0 : 0<a) (B0 : b<1) (P0 : 0<p)
    (Zψ : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) (Zχ : ∀x:ℝ×ℝ,x.1∉Icc a b→χ x=0)
    (E : ∀ᵐx ∂diskMeasure,x∈Icc a b×ˢIcc (0:ℝ) (2*π)→
      x∈fullRetained p (measuredGraphHeight (physicalCovariantSpatialLine h ψ s)) ∧ x∈fullRetained p (measuredGraphHeight h)):
    let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
    weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s)-
      weakTemporalCovariantCutArea p h u=
      (∫x in K,covariantChartLineArea H P Q R A ψ χ (s,x) ∂diskMeasure)-
      (∫x in K,covariantChartLineArea H P Q R A ψ χ (0,x) ∂diskMeasure) := by
  dsimp only
  let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
  have KC:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have T:∀x∈K,x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨A0.trans_le X.1.1,X.1.2.trans_lt B0⟩
  let f:=fun x=>covariantChartLineArea H P Q R A ψ χ (s,x)
  let g:=fun x=>covariantChartLineArea H P Q R A ψ χ (0,x)
  have LC (l : ℝ):ContinuousOn (fun x=>covariantChartLineArea H P Q R A ψ χ (l,x)) K:=by
    intro x X
    have L:=covariant_chart_line_area_continuousAt M.heightSmooth.continuous M.spatialRadialSmooth.continuous
      M.spatialAngularSmooth.continuous M.temporalRadialSmooth.continuous M.temporalAngularSmooth.continuous Cψ Cχ
      (z:=(l,x)) (T x X)
    exact (L.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have I1:IntegrableOn f K diskMeasure:=(LC s).integrableOn_compact KC
  have I0:IntegrableOn g K diskMeasure:=(LC 0).integrableOn_compact KC
  have I:Integrable (K.indicator (fun x=>f x-g x)) diskMeasure:=
    (integrable_indicator_iff KC.measurableSet).mpr (I1.sub I0)
  have J:=actual_weak_temporal_cut_density_integrable S U P0
  have L:=actual_covariant_compact_cut_line_density_difference S.shape M Cψ Cχ G Zψ Zχ E
  have JJ:Integrable (weakTemporalPhysicalCutDensity p (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s)) diskMeasure:=by
    apply (I.add J).congr
    filter_upwards [L] with x X
    change K.indicator (fun x=>f x-g x) x+weakTemporalPhysicalCutDensity p h u x=_
    change weakTemporalPhysicalCutDensity p (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s) x-
      weakTemporalPhysicalCutDensity p h u x=K.indicator (fun x=>f x-g x) x at X
    linarith only [X]
  have E0:(∫x,weakTemporalPhysicalCutDensity p (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s) x ∂diskMeasure)-
    (∫x,weakTemporalPhysicalCutDensity p h u x ∂diskMeasure)=
      (∫x in K,f x ∂diskMeasure)-(∫x in K,g x ∂diskMeasure):=by
    rw [←integral_sub JJ J]
    change (∫x,weakTemporalPhysicalCutDensity p (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s) x-
      weakTemporalPhysicalCutDensity p h u x ∂diskMeasure)=_
    rw [integral_congr_ae L,integral_indicator KC.measurableSet,integral_sub I1 I0]
  unfold weakTemporalPhysicalCutDensity at E0
  rw [integral_indicator,integral_indicator] at E0
  · exact E0
  · exact full_retained_measurable p S.shape.measuredHeight
  · exact full_retained_measurable p (by
      unfold physicalCovariantSpatialLine sumPhysicalGraph scalePhysicalGraph measuredGraphHeight
      exact S.shape.measuredHeight.add (Cψ.continuous.measurable.const_mul s))


#print axioms actual_covariant_compact_cut_line_integral_difference
end AdS4CFT3.DiskQES.Covariant
