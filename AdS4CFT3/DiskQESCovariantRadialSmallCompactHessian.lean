import AdS4CFT3.DiskQESCovariantRadialSmallIntegratedCoercivity
import AdS4CFT3.DiskQESCovariantCompactHessianLine

/-! # Compact physical spatial Hessian at the exact coupled radial solution

The literal Hessian of an arbitrary compact C² periodic
spatial test is integrable and exactly equals the second
derivative of the true finite collar area. It agrees with
the full-disk Hessian because the test and both true jets
vanish outside the collar. No assumed QFT Hessian enters:
the prescribed spatial state work is affine.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

def SmallActualCovariantRadialSolution.heightChart {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):ℝ×ℝ→ℝ:=radialChart S.height
def SmallActualCovariantRadialSolution.spatialSlopeChart {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):ℝ×ℝ→ℝ:=radialChart (radialClosedHeightExtension S.spaceSlope)
def SmallActualCovariantRadialSolution.temporalSlopeChart {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):ℝ×ℝ→ℝ:=radialChart (radialClosedHeightExtension S.timeSlope)

theorem SmallActualCovariantRadialSolution.chart_smooth_data {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    Continuous S.heightChart ∧ Continuous S.spatialSlopeChart ∧ Continuous S.temporalSlopeChart ∧
    ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→0<determinant x.1 (S.heightChart x) (S.spatialSlopeChart x) 0 (S.temporalSlopeChart x) 0 := by
  refine ⟨(radial_closed_height_extension_continuous S.pair.1.1).comp continuous_fst,
    (radial_closed_height_extension_continuous S.spaceSlope).comp continuous_fst,
    (radial_closed_height_extension_continuous S.timeSlope).comp continuous_fst,?_⟩
  intro x X
  have E:=S.actual_inverse X
  change 0<radialCovariantDet x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
    (radialClosedHeightExtension S.timeSlope x.1)
  rw [←(S.height_derivatives X).1.deriv,←(S.height_derivatives X).2.deriv]
  exact E.1

theorem SmallActualCovariantRadialSolution.chart_hessian_zero_exact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (x : ℝ×ℝ):
    covariantChartLineHessian S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x)=
      S.spatialHessianDensity (compactChartGraph ψ) x := by
  unfold covariantChartLineHessian covariantVariedChart SmallActualCovariantRadialSolution.spatialHessianDensity
    SmallActualCovariantRadialSolution.heightChart SmallActualCovariantRadialSolution.spatialSlopeChart
    SmallActualCovariantRadialSolution.temporalSlopeChart radialChart
  rw [compact_chart_radial_eq C,compact_chart_angular_eq C]
  have R:compactChartPartialR (0:ℝ×ℝ→ℝ) x=0:=by unfold compactChartPartialR;simp
  have A:compactChartPartialA (0:ℝ×ℝ→ℝ) x=0:=by unfold compactChartPartialA;simp
  simp only [zero_mul,add_zero,Pi.zero_apply,R,A]
  rfl

theorem SmallActualCovariantRadialSolution.hessian_outside_compact_zero {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (C : ContDiff ℝ 2 ψ) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) {x : ℝ×ℝ} (X : x.1∉Icc a b):
    S.spatialHessianDensity (compactChartGraph ψ) x=0 := by
  obtain ⟨R,A⟩:=compact_chart_derivatives_outside Z (φ:=x.2) X
  unfold SmallActualCovariantRadialSolution.spatialHessianDensity
  rw [R,A]
  change covariantNormalSecondVariationDensity x.1 _ _ 0 _ 0 (ψ x) 0 0 0 0=0
  rw [Z x X]
  unfold covariantNormalSecondVariationDensity covariantDetFirstHalf covariantDetSecondHalf
    normalTemporalMixSecondHalf normalTemporalMixFirst normalMinorFirst normalMinorSecondHalf K minor
  simp

theorem SmallActualCovariantRadialSolution.compact_hessian_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (C : ContDiff ℝ 2 ψ) (A : 0<a) (B : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    Integrable (S.spatialHessianDensity (compactChartGraph ψ)) diskMeasure ∧
    (∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
      covariantChartLineHessian S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x) ∂diskMeasure)=
      ∫x,S.spatialHessianDensity (compactChartGraph ψ) x ∂diskMeasure := by
  let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
  have KC:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨CH,CP,CR,D⟩:=S.chart_smooth_data
  have D0:∀x∈K,0<covariantChartLineDeterminant S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x):=by
    intro x X
    rw [covariant_chart_line_zero_det]
    exact D x ⟨A.trans_le X.1.1,X.1.2.trans_lt B⟩
  have C0:ContinuousOn (fun x=>S.spatialHessianDensity (compactChartGraph ψ) x) K:=by
    intro x X
    have E:=covariant_chart_line_hessian_continuousAt CH CP continuous_const CR continuous_const C contDiff_const
      (z:=(0,x)) (show x.1∈Ioo (0:ℝ) 1 from ⟨A.trans_le X.1.1,X.1.2.trans_lt B⟩) (D0 x X)
    have E1:(fun x=>covariantChartLineHessian S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x))=
        S.spatialHessianDensity (compactChartGraph ψ):=funext fun y=>S.chart_hessian_zero_exact C y
    have E2:= (E.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt (s:=K)
    change ContinuousWithinAt (fun y:ℝ×ℝ=>covariantChartLineHessian S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,y)) K x at E2
    rwa [E1] at E2

  have E:(K.indicator (S.spatialHessianDensity (compactChartGraph ψ)))=ᵐ[diskMeasure]
      S.spatialHessianDensity (compactChartGraph ψ):=by
    filter_upwards [ae_actual_angular_chart] with x X
    by_cases Y:x∈K
    · rw [indicator_of_mem Y]
    · rw [indicator_of_notMem Y,S.hessian_outside_compact_zero C Z (fun W=>Y ⟨W,Ioc_subset_Icc_self X⟩)]
  constructor
  · exact ((integrable_indicator_iff KC.measurableSet).mpr (C0.integrableOn_compact KC)).congr E
  · rw [show (fun x=>covariantChartLineHessian S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x))=
      S.spatialHessianDensity (compactChartGraph ψ) from funext fun x=>S.chart_hessian_zero_exact C x,
      ←integral_indicator KC.measurableSet,integral_congr_ae E]

theorem SmallActualCovariantRadialSolution.compact_spatial_hessian_coercivity {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (C : ContDiff ℝ 2 ψ) (P : CirclePeriodicGraph (compactChartGraph ψ))
    (A : 0<a) (B : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    (1/2)*graphQuadValue (compactChartGraph ψ)≤
      ∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
        covariantChartLineHessian S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x) ∂diskMeasure := by
  obtain ⟨I,E⟩:=S.compact_hessian_integrable C A B Z
  rw [E]
  exact S.spatial_hessian_coercive_integral (compact_chart_trial_physical C P A B Z) I

#print axioms SmallActualCovariantRadialSolution.compact_spatial_hessian_coercivity
end AdS4CFT3.DiskQES.Covariant
