import AdS4CFT3.DiskQESAngularRadialAffineActualSlope

/-!
# Genuine closed-chart state current traces
The true natural radial tail current is continuous on the
closed physical interval for any supplied L² source.
Its rim value is the actual integrated state load, and its
axis value is zero. These are derived from the true
interval primitive, not imposed as independent boundary
conditions.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular

theorem radial_affine_current_continuousOn_closed {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):ContinuousOn (radialAffineStateCurrent eps F) (Icc (0:ℝ) 1) := by
  have I:=radial_affine_source_interval_integrable S
  have C:ContinuousOn (fun t=>∫x in 0..t,F x) (Icc (0:ℝ) 1):=by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' I
      (a:=(0:ℝ)) left_mem_uIcc
  have M:ContinuousOn (fun t=>-eps*((∫x in (0:ℝ)..1,F x)-(∫x in 0..t,F x))) (Icc (0:ℝ) 1):=
    continuousOn_const.mul (continuousOn_const.sub C)
  apply M.congr
  intro t T
  unfold radialAffineStateCurrent
  have I0:IntervalIntegrable F volume 0 t:=I.mono_set (by
    rw [uIcc_of_le T.1,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right T.2)
  have I1:IntervalIntegrable F volume t 1:=I.mono_set (by
    rw [uIcc_of_le T.2,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left T.1)
  have E:=intervalIntegral.integral_add_adjacent_intervals I0 I1
  rw [←E]
  ring

theorem radial_affine_current_rim_limit {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):
    Tendsto (radialAffineStateCurrent eps F) (𝓝[>] (0:ℝ)) (𝓝 (-eps*(∫x in (0:ℝ)..1,F x))) := by
  have C:=radial_affine_current_continuousOn_closed S
  have L:=C 0 ⟨le_rfl,zero_le_one⟩
  exact L.tendsto.mono_left (le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Icc_mem_nhdsGT zero_lt_one)))

theorem radial_affine_current_axis_limit {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):
    Tendsto (radialAffineStateCurrent eps F) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have C:=radial_affine_current_continuousOn_closed S
  have L:=C 1 ⟨zero_le_one,le_rfl⟩
  have A:=L.tendsto.mono_left (le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Icc_mem_nhdsLT zero_lt_one)))
  simpa [radialAffineStateCurrent] using A

#print axioms radial_affine_current_rim_limit
#print axioms radial_affine_current_axis_limit
end AdS4CFT3.DiskQES.Angular
