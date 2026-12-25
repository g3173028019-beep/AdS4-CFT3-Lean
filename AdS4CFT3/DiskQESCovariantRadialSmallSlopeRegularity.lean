import AdS4CFT3.DiskQESCovariantRadialSmallActualSolution

/-! # Actual local differentiability of both reconstructed radial slopes

The normalized tails are differentiable away from the true axis,
the spatial height is differentiable by the UV prefix law, and
the positive Lorentzian inverse gap makes both coupled nonlinear
slope maps differentiable in the full open interval. This gives
strong actual C²-in-the-interior graph jets rather than a
merely continuous fixed point. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.normalized_differentiable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    DifferentiableAt ℝ (radialClosedHeightExtension S.pair.1.2) t ∧
    DifferentiableAt ℝ (radialClosedHeightExtension S.timeNorm) t := by
  have E:=radial_closed_tail_normalized_differentiable (radialSmallBackreaction S.pair S.timeNorm+Fs) T
  have E0:radialClosedHeightExtension S.pair.1.2=
      fun s=> -radialClosedHeightExtension (radialClosedTailAverage (radialSmallBackreaction S.pair S.timeNorm+Fs)) s:=by
    rw [←S.fixed_components.2]
    rfl
  rw [E0]
  exact ⟨E.neg,radial_closed_tail_normalized_differentiable Ft T⟩

theorem SmallActualCovariantRadialSolution.slopes_differentiable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    DifferentiableAt ℝ (radialClosedHeightExtension S.spaceSlope) t ∧
    DifferentiableAt ℝ (radialClosedHeightExtension S.timeSlope) t := by
  let h:=S.height
  let y:=radialClosedHeightExtension S.pair.1.2
  let k:=radialClosedHeightExtension S.timeNorm
  have H:DifferentiableAt ℝ h t:=(S.height_derivatives T).1.differentiableAt
  have Y:DifferentiableAt ℝ y t:=(S.normalized_differentiable T).1
  have K:DifferentiableAt ℝ k t:=(S.normalized_differentiable T).2
  have T0:=Ioo_subset_Icc_self T
  have y0:|y t|≤1/16:=by
    unfold y
    rw [radial_closed_height_extension_eq _ T0]
    exact (radial_small_box_bounds S.pair ⟨t,T0⟩).2
  have A: (1:ℝ)+t≠0:=by linarith only [T.1]
  have G:0<radialNormalizedGap t (h t) (y t) (k t):=
    lt_of_lt_of_le (by norm_num) (radial_normalized_gap_spatial_bound T0 (y0.trans (by norm_num)))
  have W:DifferentiableAt ℝ radialSlopeWeight t:=by
    unfold radialSlopeWeight
    exact ((differentiableAt_id.pow 2).div ((differentiableAt_const (c:=(1:ℝ))).add differentiableAt_id) A)
  have V:DifferentiableAt ℝ radialGapWeight t:=by
    unfold radialGapWeight
    exact (((differentiableAt_id.pow 4).mul ((differentiableAt_const (c:=(1:ℝ))).sub differentiableAt_id)).div
      ((differentiableAt_const (c:=(1:ℝ))).add differentiableAt_id) A)
  have R:DifferentiableAt ℝ (fun s=>radialInverseRedshift (h s)) t:=by
    unfold radialInverseRedshift
    exact (H.const_mul _).exp
  have J:DifferentiableAt ℝ (fun s=>radialNormalizedGap s (h s) (y s) (k s)) t:=by
    unfold radialNormalizedGap
    exact (differentiableAt_const (c:=(1:ℝ))).sub (V.mul ((Y.pow 2).sub (R.mul (K.pow 2))))
  have J0:DifferentiableAt ℝ (fun s=>sqrt (radialNormalizedGap s (h s) (y s) (k s))) t:=J.sqrt G.ne'
  constructor
  · apply ((W.mul Y).div J0 (sqrt_pos.mpr G).ne').congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with s S0
    have S1:=Ioo_subset_Icc_self S0
    change radialClosedHeightExtension S.spaceSlope s=radialNormalizedSpatial s (h s) (y s) (k s)
    unfold h y k SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ S1,radial_closed_height_extension_eq _ S1,
      radial_closed_height_extension_eq _ S1,radial_closed_height_extension_eq _ S1]
    rfl
  · apply (((W.mul R).mul K).div J0 (sqrt_pos.mpr G).ne').congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with s S0
    have S1:=Ioo_subset_Icc_self S0
    change radialClosedHeightExtension S.timeSlope s=radialNormalizedTemporal s (h s) (y s) (k s)
    unfold h y k SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ S1,radial_closed_height_extension_eq _ S1,
      radial_closed_height_extension_eq _ S1,radial_closed_height_extension_eq _ S1]
    rfl

theorem SmallActualCovariantRadialSolution.actual_slope_bounds {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : RadialClosedChart):
    |S.spaceSlope t|≤(t:ℝ)^2/8 ∧ |S.timeSlope t|≤(t:ℝ)^2/4 := by
  obtain ⟨H,Y⟩:=radial_small_box_bounds S.pair t
  have K0:‖S.timeNorm‖≤1/16:=(radial_closed_tail_norm_le Ft).trans S.temporalSmall
  have K:|S.timeNorm t|≤1/16:=(S.timeNorm.norm_coe_le_norm t).trans K0
  exact radial_small_slope_bounds t.2 H Y K

#print axioms SmallActualCovariantRadialSolution.slopes_differentiable
end AdS4CFT3.DiskQES.Covariant
