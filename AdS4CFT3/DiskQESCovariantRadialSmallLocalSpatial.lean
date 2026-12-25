import AdS4CFT3.DiskQESCovariantRadialSmallAllTestStationarity
import AdS4CFT3.DiskQESCovariantRadialSmallCompactHessian
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # True local spatial-line stability for the actual small coupled radial solution

The two true normal equations supply stationarity, not
minimization by themselves. For every nonzero compact periodic
physical spatial line at fixed temporal profile, the actual
integrated second derivative is strictly positive by the
nonlinear spatial Hessian and physical Hardy estimate.
The genuine finite collar area plus the supplied affine spatial
state work is therefore a local minimum, even for nonradial
test functions. The actual fixed-spatial temporal maximum
was established separately.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.spatial_force_affine {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    SmallRadialAffineState 1 (radialClosedHeightExtension Fs) := by
  have C:=radial_closed_height_extension_continuous Fs
  have B:∀t,‖radialClosedHeightExtension Fs t‖≤1/32:=fun t=>
    (radial_closed_height_extension_bound _ t).trans S.sourceSmall
  exact ⟨actual_bounded_radial_source_memLp C.measurable B,C.measurable,
    fun _ _=>C.continuousAt,zero_le_one,by
      rw [one_mul]
      exact (actual_bounded_radial_source_L2 (by norm_num) C.measurable B).trans_lt (by norm_num)⟩

theorem SmallActualCovariantRadialSolution.compact_spatial_first_line_zero {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (C : ContDiff ℝ 2 ψ) (P : CirclePeriodicGraph (compactChartGraph ψ))
    (A : 0<a) (B : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    (∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
      covariantChartLineDerivative S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x) ∂diskMeasure)+
      ∫x,radialClosedHeightExtension Fs x.1*ψ x ∂diskMeasure=0 := by
  let g:=compactChartGraph ψ
  let G:=compact_chart_trial_physical C P A B Z
  let f:=fun x:ℝ×ℝ=>radialAffineStateCurrent 1 (radialClosedHeightExtension S.spatialNetForce) x.1*measuredGraphR g x
  let n:=fun x:ℝ×ℝ=>radialClosedHeightExtension S.spatialNetForce x.1*measuredGraphHeight g x
  let j:=fun x:ℝ×ℝ=>radialClosedHeightExtension Fs x.1*measuredGraphHeight g x
  have IF:Integrable f diskMeasure:=actual_radial_affine_area_work_integrable S.spatial_net_force_affine G
  have IN:Integrable n diskMeasure:=actual_radial_affine_state_work_integrable S.spatial_net_force_affine G
  have IJ:Integrable j diskMeasure:=actual_radial_affine_state_work_integrable S.spatial_force_affine G
  have I:=actual_radial_affine_all_test_weak_equation S.spatial_net_force_affine G
  change (∫x,f x ∂diskMeasure)+1*(∫x,n x ∂diskMeasure)=0 at I
  rw [one_mul] at I
  have E:(fun x:ℝ×ℝ=>covariantChartLineDerivative S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x))=
      fun x=>actualChartNormalVariation S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 x:=
    funext (covariant_chart_line_zero_variation _ _ _ _ _ _ _)
  rw [E]
  have E0:=covariant_actual_spatial_variation_full_disk (H:=S.heightChart)
    (P:=S.spatialSlopeChart) (Q:=0) (R:=S.temporalSlopeChart) (A:=0) C Z
  change (∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
    actualChartNormalVariation S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 x ∂diskMeasure)=_ at E0
  rw [E0]
  have R:(fun x:ℝ×ℝ=>regularSpatialHeightForce S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 x*ψ x+
      regularSpatialMomentumR S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 x*compactChartPartialR ψ x+
      regularSpatialMomentumA S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 x*compactChartPartialA ψ x)
      =ᵐ[diskMeasure] fun x=>f x+n x-j x:=by
    filter_upwards [ae_actual_depth] with x X
    have T:=Ioo_subset_Icc_self X
    have D:=S.height_derivatives X
    obtain ⟨_,J,K⟩:=S.actual_inverse X
    have M:=radial_chart_momenta S.height (radialClosedHeightExtension S.spaceSlope)
      (radialClosedHeightExtension S.timeSlope) x
    unfold SmallActualCovariantRadialSolution.heightChart SmallActualCovariantRadialSolution.spatialSlopeChart
      SmallActualCovariantRadialSolution.temporalSlopeChart
    rw [M.1,M.2.2.1,M.2.2.2.2,←D.1.deriv,←D.2.deriv,J,K]
    unfold f n j
    rw [←S.spatial_current_tail T,S.spatial_net_force_actual X,radial_covariant_height_source_current,K]
    unfold measuredGraphHeight measuredGraphR g
    rw [compact_chart_radial_eq C]
    unfold compactChartGraph
    ring
  rw [integral_congr_ae R]
  have I0:Integrable (fun x=>f x+n x) diskMeasure:=IF.add IN
  rw [integral_sub I0 IJ,integral_add IF IN]
  change (∫x,f x ∂diskMeasure)+(∫x,n x ∂diskMeasure)-(∫x,j x ∂diskMeasure)+(∫x,j x ∂diskMeasure)=0
  linarith only [I]

theorem SmallActualCovariantRadialSolution.compact_spatial_line_local_min {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (C : ContDiff ℝ 2 ψ) (P : CirclePeriodicGraph (compactChartGraph ψ))
    (A : 0<a) (B : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0)
    (Q : 0<graphQuadValue (compactChartGraph ψ)):
    IsLocalMin (fun s=>(∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
      covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (s,x) ∂diskMeasure)+
      s*(∫x,radialClosedHeightExtension Fs x.1*ψ x ∂diskMeasure)) 0 := by
  let f:=fun s=>∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
      covariantChartLineArea S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (s,x) ∂diskMeasure
  let c:=∫x,radialClosedHeightExtension Fs x.1*ψ x ∂diskMeasure
  let g:=fun s:ℝ=>f s+s*c
  have E:=S.compact_spatial_first_line_zero C P A B Z
  obtain ⟨CH,CP,CR,D⟩:=S.chart_smooth_data
  obtain ⟨L1,L2,F⟩:=actual_covariant_compact_chart_second_derivative (Q:=0) (A:=0) (χ:=0) CH CP continuous_const CR continuous_const
    C contDiff_const A B D
  have Lg:HasDerivAt g 0 0:=by
    have V:HasDerivAt g ((∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
      covariantChartLineDerivative S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x) ∂diskMeasure)+1*c) 0:=
      L1.add ((hasDerivAt_id (0:ℝ)).mul_const c)
    rw [one_mul] at V
    exact V.congr_deriv E
  have J:=S.compact_spatial_hessian_coercivity C P A B Z
  have Q0:0<∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
      covariantChartLineHessian S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x) ∂diskMeasure:=by
    linarith only [Q,J]
  have J0:HasDerivAt (deriv g) (∫x in Icc a b×ˢIcc (0:ℝ) (2*π),
      covariantChartLineHessian S.heightChart S.spatialSlopeChart 0 S.temporalSlopeChart 0 ψ 0 (0,x) ∂diskMeasure) 0:=by
    apply (L2.add_const c).congr_of_eventuallyEq
    filter_upwards [F] with s X
    change deriv (fun v=>f v+v*c) s=deriv f s+c
    change DifferentiableAt ℝ f s at X
    have H0:HasDerivAt (fun v:ℝ=>v*c) (1*c) s:=(hasDerivAt_id s).mul_const c
    have H:HasDerivAt (fun v:ℝ=>v*c) c s:=H0.congr_deriv (one_mul c)
    have V:=deriv_add X H.differentiableAt
    change deriv (fun v=>f v+v*c) s=deriv f s+deriv (fun v:ℝ=>v*c) s at V
    rwa [H.deriv] at V
  exact isLocalMin_of_deriv_deriv_pos (by rw [J0.deriv];exact Q0) Lg.deriv Lg.continuousAt

#print axioms SmallActualCovariantRadialSolution.compact_spatial_line_local_min
end AdS4CFT3.DiskQES.Covariant
