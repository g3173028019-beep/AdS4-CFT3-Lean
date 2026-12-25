import AdS4CFT3.DiskQESCovariantRadialJacobiCoefficientDerivative

/-! # Actual C¹ radial background coefficients

The fixed-point radial height has its actual continuous
slope, and each normalized tail has the exact quotient
derivative (tail-average − driving function)/(1−t).
These derivatives are continuous on the physical
interior, since the original prescribed radial sources
are continuous. The genuine nonlinear Hamilton inverse
with positive gap then supplies C¹ spatial and time
slopes. No extra smoothness of the background is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_closed_tail_normalized_hasDerivAt (f:RadialClosedHeight) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    HasDerivAt (radialClosedHeightExtension (radialClosedTailAverage f))
      ((radialClosedHeightExtension (radialClosedTailAverage f) t-radialClosedHeightExtension f t)/(1-t)) t:=by
  let m:=radialClosedHeightExtension (radialClosedTailAverage f)
  have N:1-t≠0:=(sub_pos.mpr T.2).ne'
  have D:HasDerivAt (fun s:ℝ=>1-s) (-1) t:=by
    simpa using (hasDerivAt_const t (1:ℝ)).fun_sub (hasDerivAt_id' t)
  have E:HasDerivAt (fun s=>(1-s)*m s/(1-s))
      ((m t-radialClosedHeightExtension f t)/(1-t)) t:=by
    apply ((radial_closed_tail_actual_derivative f T).div D N).congr_deriv
    field_simp [N]
    ring
  apply E.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with s S
  change m s=(1-s)*m s/(1-s)
  field_simp [(sub_pos.mpr S.2).ne']

theorem actual_C1_of_continuous_derivative {f d:ℝ→ℝ}
    (D:∀t∈Ioo (0:ℝ) 1,HasDerivAt f (d t) t) (C:ContinuousOn d (Ioo (0:ℝ) 1)):
    ContDiffOn ℝ 1 f (Ioo (0:ℝ) 1):=by
  apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).2
  refine ⟨fun t T=>(D t T).differentiableAt.differentiableWithinAt,?_⟩
  apply C.congr
  intro t T
  rw [derivWithin_of_isOpen isOpen_Ioo T,(D t T).deriv]

theorem radial_closed_tail_normalized_C1 (f:RadialClosedHeight):
    ContDiffOn ℝ 1 (radialClosedHeightExtension (radialClosedTailAverage f)) (Ioo (0:ℝ) 1):=by
  apply actual_C1_of_continuous_derivative (d:=fun t=>
    (radialClosedHeightExtension (radialClosedTailAverage f) t-radialClosedHeightExtension f t)/(1-t))
  · intro t T
    exact radial_closed_tail_normalized_hasDerivAt f T
  · have C:=radial_closed_height_extension_continuous (radialClosedTailAverage f)
    have F:=radial_closed_height_extension_continuous f
    exact (C.sub F).continuousOn.div ((continuous_const.sub continuous_id).continuousOn)
      (fun t T=>(sub_pos.mpr T.2).ne')

theorem SmallActualCovariantRadialSolution.background_height_C1 {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    ContDiffOn ℝ 1 S.height (Ioo (0:ℝ) 1) :=
  actual_C1_of_continuous_derivative (fun _ T=>(S.height_derivatives T).1)
    (radial_closed_height_extension_continuous S.spaceSlope).continuousOn

theorem SmallActualCovariantRadialSolution.background_normalized_tails_C1 {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    ContDiffOn ℝ 1 (radialClosedHeightExtension S.pair.1.2) (Ioo (0:ℝ) 1) ∧
      ContDiffOn ℝ 1 (radialClosedHeightExtension S.timeNorm) (Ioo (0:ℝ) 1):=by
  have E:radialClosedHeightExtension S.pair.1.2=
      fun s=>-radialClosedHeightExtension (radialClosedTailAverage (radialSmallBackreaction S.pair S.timeNorm+Fs)) s:=by
    rw [←S.fixed_components.2];rfl
  rw [E]
  exact ⟨(radial_closed_tail_normalized_C1 _).neg,radial_closed_tail_normalized_C1 Ft⟩

theorem SmallActualCovariantRadialSolution.background_slopes_C1 {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    ContDiffOn ℝ 1 (radialClosedHeightExtension S.spaceSlope) (Ioo (0:ℝ) 1) ∧
      ContDiffOn ℝ 1 (radialClosedHeightExtension S.timeSlope) (Ioo (0:ℝ) 1):=by
  let h:=S.height
  let y:=radialClosedHeightExtension S.pair.1.2
  let k:=radialClosedHeightExtension S.timeNorm
  have H:ContDiffOn ℝ 1 h (Ioo (0:ℝ) 1):=S.background_height_C1
  obtain ⟨Y,K⟩:=S.background_normalized_tails_C1
  change ContDiffOn ℝ 1 y (Ioo (0:ℝ) 1) at Y
  change ContDiffOn ℝ 1 k (Ioo (0:ℝ) 1) at K
  have D:∀t∈Ioo (0:ℝ) 1,(1:ℝ)+t≠0:=fun t T=>by linarith only [T.1]
  have F:ContDiffOn ℝ 1 radialSlopeWeight (Ioo (0:ℝ) 1):=by
    unfold radialSlopeWeight
    exact (contDiffOn_id.pow 2).div (contDiffOn_const.add contDiffOn_id) D
  have G:ContDiffOn ℝ 1 radialGapWeight (Ioo (0:ℝ) 1):=by
    unfold radialGapWeight
    exact ((contDiffOn_id.pow 4).mul (contDiffOn_const.sub contDiffOn_id)).div (contDiffOn_const.add contDiffOn_id) D
  have R:ContDiffOn ℝ 1 (fun t=>radialInverseRedshift (h t)) (Ioo (0:ℝ) 1):=by
    unfold radialInverseRedshift
    fun_prop
  have Q:ContDiffOn ℝ 1 (fun t=>radialNormalizedGap t (h t) (y t) (k t)) (Ioo (0:ℝ) 1):=by
    unfold radialNormalizedGap
    exact contDiffOn_const.sub (G.mul ((Y.pow 2).sub (R.mul (K.pow 2))))
  have Qpos:∀t∈Ioo (0:ℝ) 1,0<radialNormalizedGap t (h t) (y t) (k t):=by
    intro t T
    have T0:=Ioo_subset_Icc_self T
    have Y0:|y t|≤1/16:=by
      unfold y
      rw [radial_closed_height_extension_eq _ T0]
      exact (radial_small_box_bounds S.pair ⟨t,T0⟩).2
    exact lt_of_lt_of_le (by norm_num) (radial_normalized_gap_spatial_bound T0 (Y0.trans (by norm_num)))
  have SQ:ContDiffOn ℝ 1 (fun t=>sqrt (radialNormalizedGap t (h t) (y t) (k t))) (Ioo (0:ℝ) 1):=
    Q.sqrt (fun t T=>(Qpos t T).ne')
  constructor
  · have E0:ContDiffOn ℝ 1 (fun t=>radialNormalizedSpatial t (h t) (y t) (k t)) (Ioo (0:ℝ) 1):=
      (F.mul Y).div SQ (fun t T=>(sqrt_pos.mpr (Qpos t T)).ne')
    apply E0.congr
    intro t T
    have T0:=Ioo_subset_Icc_self T
    unfold h y k SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0,
      radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0]
    rfl
  · have E0:ContDiffOn ℝ 1 (fun t=>radialNormalizedTemporal t (h t) (y t) (k t)) (Ioo (0:ℝ) 1):=
      ((F.mul R).mul K).div SQ (fun t T=>(sqrt_pos.mpr (Qpos t T)).ne')
    apply E0.congr
    intro t T
    have T0:=Ioo_subset_Icc_self T
    unfold h y k SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0,
      radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0]
    rfl

#print axioms SmallActualCovariantRadialSolution.background_slopes_C1
end AdS4CFT3.DiskQES.Covariant
