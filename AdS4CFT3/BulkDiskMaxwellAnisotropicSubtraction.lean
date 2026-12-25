import AdS4CFT3.BulkDiskMaxwellShearedKernel

/-! # Integrating both variables of the current-sheared disk area
The compact spacelike neighborhood and rational determinant kernel
let us differentiate the true double integral and measure the trace.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.DiskShear

theorem double_derivative (B C : Plane) :
    HasDerivAt (total B C) (∫t in (0:ℝ)..1,∫θ in (0:ℝ)..2*π,regular B C 0 t θ) 0 := by
  have A:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun (p:ℝ×ℝ) θ=>regular B C p.1 p.2 θ) (μ:=volume) (regular_joint B C) 0 (2*π)
  have D:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun η t=>∫θ in (0:ℝ)..2*π,regular B C η t θ) (μ:=volume) A 0 1
  have V : total B C 0=0 := by simp [total,raw,determinant,gram]
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (D.continuousAt (x:=(0:ℝ))).continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,(uniform_spacelike B C).filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ))] with η N U
  have nz : η≠0:=by simpa using N
  have E : total B C η=η*∫t in (0:ℝ)..1,∫θ in (0:ℝ)..2*π,regular B C η t θ := by
    unfold total; rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo; intro t T; rw [uIoo_of_le zero_le_one] at T
    dsimp only; rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro θ W
    rw [uIcc_of_le (by positivity : 0≤2*π)] at W
    exact rational B C T.1 (U (t,θ) ⟨Ioo_subset_Icc_self T,W⟩).le
  rw [slope_def_field,E,V,sub_zero,sub_zero]; field_simp [nz]

theorem angular_mean {t : ℝ} (T : 0<t) (B C : Plane) :
    (∫θ in (0:ℝ)..2*π,regular B C 0 t θ)=2*π*((1+t^2)*iso (profile B C t)/2) := by
  let A:=profile B C t
  calc _ = ∫θ in (0:ℝ)..2*π,t^2*readout A t θ := by
          apply intervalIntegral.integral_congr; intro θ _; dsimp [regular,determinant,gram,readout,A]
          simp; field_simp [T.ne'] <;> ring
       _ = _ := by rw [intervalIntegral.integral_const_mul,true_angular_integral]; dsimp [A]; field_simp [T.ne'] <;> ring

theorem full_metric_first_variation (B C : Plane) :
    HasDerivAt (total B C) (2*π*(3*iso B/8+4*iso C/15)) 0 := by
  apply (double_derivative B C).congr_deriv
  have V : (∫t in (0:ℝ)..1,∫θ in (0:ℝ)..2*π,regular B C 0 t θ)=
      2*π*responseValue (RN.modeProfile (3*iso B) (-4*iso C) 1) := by
    unfold responseValue; rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo; intro t T; rw [uIoo_of_le zero_le_one] at T
    dsimp only; rw [angular_mean T.1]; unfold RN.modeProfile profile iso; dsimp; ring
  rw [V,RN.charged_moment]; ring

#print axioms double_derivative
#print axioms full_metric_first_variation
end AdS4CFT3.BulkDiskModular.Maxwell.DiskShear
