import AdS4CFT3.DiskQESCovariantPhysicalTwoNormalLine
import AdS4CFT3.DiskQESCovariantWeakTemporalLoss

/-! # Actual compact spatial test preserves fixed-spatial temporal bounds

A genuine compact C² periodic chart test has bounded physical
scaled slope quadratic on its actual collar. Outside the collar
both real derivatives vanish. Adding this physical test to a
fixed-spatial finite graph therefore retains a finite scaled
slope bound on the full measured disk, with the nonlinear
height-dependent redshift bounded by actual cubic physical
height. This makes the complete temporal maximization theorem
available for each physical spatial-line competitor.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem compact_chart_actual_scaled_slope_bound {ψ : ℝ×ℝ→ℝ}
    (C : ContDiff ℝ 2 ψ) {a b : ℝ} (A : 0<a) (B : b<1)
    (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    ∃M≥0,spatialGraphScaledSlopeBound (compactChartGraph ψ) M := by
  let K0:=Icc a b×ˢIcc (0:ℝ) (2*π)
  have KC:IsCompact K0:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨R,A0⟩:=compact_chart_partials_differentiable C
  have T:∀x∈K0,x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨A.trans_le X.1.1,X.1.2.trans_lt B⟩
  let f:=fun x:ℝ×ℝ=>K x.1 (compactChartPartialR ψ x) (compactChartPartialA ψ x)
  have F:ContinuousOn f K0:=by
    intro x X
    have H:ContinuousAt (fun x:ℝ×ℝ=>ang x.1) x:=by unfold ang;fun_prop
    unfold f K
    exact ((H.mul (R.continuous.continuousAt.pow 2)).add
      ((A0.continuous.continuousAt.pow 2).div H (ang_pos (T x X)).ne')).continuousWithinAt
  obtain ⟨M,MB⟩:=KC.exists_bound_of_continuousOn F
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  filter_upwards [ae_actual_angular_chart,ae_actual_depth] with x X Y
  unfold measuredGraphR measuredGraphA
  rw [compact_chart_radial_eq C,compact_chart_angular_eq C]
  by_cases U:x∈K0
  · exact (le_abs_self _).trans ((MB x U).trans (le_max_right _ _))
  · have U0:x.1∉Icc a b:=fun V=>U ⟨V,Ioc_subset_Icc_self X⟩
    obtain ⟨P,Q⟩:=compact_chart_derivatives_outside Z (φ:=x.2) U0
    rw [compact_chart_radial_eq C] at P
    rw [compact_chart_angular_eq C] at Q
    rw [P,Q]
    unfold K
    simp

theorem physical_scaled_slope_sum_bound {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q r s k : ℝ):
    K t (p+k*r) (q+k*s)≤2*K t p q+2*k^2*K t r s := by
  have A0:0<ang t:=ang_pos T
  have E:(p+k*r)^2≤2*p^2+2*k^2*r^2:=by nlinarith only [sq_nonneg (p-k*r)]
  have F:(q+k*s)^2≤2*q^2+2*k^2*s^2:=by nlinarith only [sq_nonneg (q-k*s)]
  unfold K
  have L:=mul_le_mul_of_nonneg_left E A0.le
  have R:=div_le_div_of_nonneg_right F A0.le
  calc
    _≤ang t*(2*p^2+2*k^2*r^2)+(2*q^2+2*k^2*s^2)/ang t:=add_le_add L R
    _=_:=by ring

theorem physical_compact_spatial_line_scaled_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {B M : ℝ} (B0 : spatialGraphScaledSlopeBound h B)
    {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (M0 : spatialGraphScaledSlopeBound (compactChartGraph ψ) M) (s : ℝ):
    spatialGraphScaledSlopeBound (physicalCovariantSpatialLine h ψ s) (2*B+2*s^2*M) := by
  obtain ⟨R,A⟩:=actual_covariant_spatial_line_derivatives H C s
  filter_upwards [R,A,B0,M0,ae_actual_depth] with x X Y B1 M1 T
  have E:K x.1 (compactChartPartialR ψ x) (compactChartPartialA ψ x)≤M:=by
    unfold measuredGraphR measuredGraphA at M1
    rwa [compact_chart_radial_eq C,compact_chart_angular_eq C] at M1
  rw [X,Y]
  apply (physical_scaled_slope_sum_bound T _ _ _ _ _).trans
  exact add_le_add (mul_le_mul_of_nonneg_left B1 (by norm_num))
    (mul_le_mul_of_nonneg_left E (by positivity))

theorem actual_compact_spatial_line_fixed_temporal_bounds {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {B : ℝ} (B0:0≤B) (U : spatialGraphScaledSlopeBound h B)
    {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (P : CirclePeriodicGraph (compactChartGraph ψ))
    {a b : ℝ} (A : 0<a) (D : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) (s : ℝ):
    ∃B' lo hi,FixedSpatialTemporalBounds (physicalCovariantSpatialLine h ψ s) B' lo hi := by
  obtain ⟨M,M0,V⟩:=compact_chart_actual_scaled_slope_bound C A D Z
  let H1:=actual_covariant_spatial_line_physical H C P A D Z s
  have K:spatialGraphScaledSlopeBound (physicalCovariantSpatialLine h ψ s) (2*B+2*s^2*M):=
    physical_compact_spatial_line_scaled_bound H U C V s
  obtain ⟨lo,hi,W⟩:=actual_fixed_spatial_temporal_bounds H1 (by positivity) K
  exact ⟨_,lo,hi,W⟩

#print axioms actual_compact_spatial_line_fixed_temporal_bounds
end AdS4CFT3.DiskQES.Covariant
