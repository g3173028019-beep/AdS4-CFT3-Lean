import AdS4CFT3.DiskQESCovariantRadialSmallTimeMaximum

/-! # Actual all-physical-test coupled first variation

The spatial current tail includes the literal Lorentzian height
force a J_t as well as the externally prescribed spatial state
force. Applying the previously verified all-angle radial flux
theorem to this *actual* source and current yields the full
coupled weak stationarity against arbitrary finite physical
nonradial graph tests. The temporal equation has the opposite
sign of the positive loss momentum. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.spatialNetForce {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):RadialClosedHeight:=
  radialSmallBackreaction S.pair S.timeNorm+Fs

theorem SmallActualCovariantRadialSolution.spatial_net_force_small {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):‖S.spatialNetForce‖≤3/64 := by
  have T:‖S.timeNorm‖≤1/16:=(radial_closed_tail_norm_le Ft).trans S.temporalSmall
  have E:=radial_small_backreaction_bound S.pair S.timeNorm T
  unfold SmallActualCovariantRadialSolution.spatialNetForce
  linarith only [norm_add_le (radialSmallBackreaction S.pair S.timeNorm) Fs,E,S.sourceSmall]

theorem SmallActualCovariantRadialSolution.spatial_net_force_affine {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    SmallRadialAffineState 1 (radialClosedHeightExtension S.spatialNetForce) := by
  have C:=radial_closed_height_extension_continuous S.spatialNetForce
  have B:∀t,‖radialClosedHeightExtension S.spatialNetForce t‖≤3/64:=fun t=>
    (radial_closed_height_extension_bound _ t).trans S.spatial_net_force_small
  exact ⟨actual_bounded_radial_source_memLp C.measurable B,C.measurable,
    fun _ _=>C.continuousAt,zero_le_one,by
      rw [one_mul]
      exact (actual_bounded_radial_source_L2 (by norm_num) C.measurable B).trans_lt (by norm_num)⟩

theorem SmallActualCovariantRadialSolution.spatial_current_tail {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    S.Js t=radialAffineStateCurrent 1 (radialClosedHeightExtension S.spatialNetForce) t := by
  unfold SmallActualCovariantRadialSolution.Js radialAffineStateCurrent
  rw [←S.fixed_components.2]
  change (1-t)*(-radialClosedHeightExtension (radialClosedTailAverage S.spatialNetForce) t)=_
  rw [mul_neg,radial_closed_height_extension_eq _ T,radial_closed_tail_identity S.spatialNetForce ⟨t,T⟩]
  ring

theorem SmallActualCovariantRadialSolution.spatial_net_force_actual {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    radialClosedHeightExtension S.spatialNetForce t=radialCovariantHeightSource t (S.height t)
      (deriv S.height t) (deriv S.time t)+radialClosedHeightExtension Fs t := by
  obtain ⟨_,_,J⟩:=S.actual_inverse T
  have E:radialClosedHeightExtension S.spatialNetForce t=radialClosedHeightExtension S.timeSlope t*S.Jt t+
      radialClosedHeightExtension Fs t:=by
    have T0:=Ioo_subset_Icc_self T
    unfold SmallActualCovariantRadialSolution.spatialNetForce SmallActualCovariantRadialSolution.Jt
    rw [radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0,
      radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0]
    rfl
  rw [E,←(S.height_derivatives T).2.deriv,←J,radial_covariant_height_source_current]

theorem SmallActualCovariantRadialSolution.spatial_all_test_weak_stationarity {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ→ℝ→ℝ} (P : PhysicalFiniteGraph ψ):
    (∫x,radialCovariantSpatialCurrent x.1 (S.height x.1) (deriv S.height x.1) (deriv S.time x.1)*
      measuredGraphR ψ x ∂diskMeasure)+
    (∫x,(radialCovariantHeightSource x.1 (S.height x.1) (deriv S.height x.1) (deriv S.time x.1)+
        radialClosedHeightExtension Fs x.1)*measuredGraphHeight ψ x ∂diskMeasure)=0 := by
  have E:=actual_radial_affine_all_test_weak_equation S.spatial_net_force_affine P
  have A:(fun x:ℝ×ℝ=>radialAffineStateCurrent 1 (radialClosedHeightExtension S.spatialNetForce) x.1*measuredGraphR ψ x)
      =ᵐ[diskMeasure] (fun x=>radialCovariantSpatialCurrent x.1 (S.height x.1) (deriv S.height x.1) (deriv S.time x.1)*
        measuredGraphR ψ x):=by
    filter_upwards [ae_actual_depth] with x X
    rw [←S.spatial_current_tail (Ioo_subset_Icc_self X),(S.actual_inverse X).2.1]
  have B:(fun x:ℝ×ℝ=>radialClosedHeightExtension S.spatialNetForce x.1*measuredGraphHeight ψ x)=ᵐ[diskMeasure]
      fun x=>(radialCovariantHeightSource x.1 (S.height x.1) (deriv S.height x.1) (deriv S.time x.1)+
        radialClosedHeightExtension Fs x.1)*measuredGraphHeight ψ x:=by
    filter_upwards [ae_actual_depth] with x X
    rw [S.spatial_net_force_actual X]
  rwa [integral_congr_ae A,integral_congr_ae B,one_mul] at E

theorem SmallActualCovariantRadialSolution.temporal_all_test_weak_stationarity {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {χ : ℝ→ℝ→ℝ} (P : PhysicalFiniteGraph χ):
    (∫x,radialCovariantTemporalCurrent x.1 (S.height x.1) (deriv S.height x.1) (deriv S.time x.1)*
      measuredGraphR χ x ∂diskMeasure)=
    ∫x,radialClosedHeightExtension Ft x.1*measuredGraphHeight χ x ∂diskMeasure := by
  have A:(fun x:ℝ×ℝ=>radialCovariantTemporalCurrent x.1 (S.height x.1) (deriv S.height x.1) (deriv S.time x.1)*
      measuredGraphR χ x)=ᵐ[diskMeasure] fun x=>S.Jt x.1*measuredGraphR χ x:=by
    filter_upwards [ae_actual_depth] with x X
    rw [(S.actual_inverse X).2.2]
  rw [integral_congr_ae A,S.temporal_all_test_work P]

#print axioms SmallActualCovariantRadialSolution.spatial_all_test_weak_stationarity
#print axioms SmallActualCovariantRadialSolution.temporal_all_test_weak_stationarity
end AdS4CFT3.DiskQES.Covariant
