import AdS4CFT3.DiskQESCovariantRadialJacobiZeroModeUVFlux

/-! # Genuine AdS UV normalization of the coupled Jacobi kinetic matrix

The small actual background reaches zero height and both
normal slopes vanish at the conformal rim. Therefore
the exact closed-chart normalized kinetic coefficients
are (1,0,−1) at t=0, and the normalized inverse has
spatial/time signs (+1,−1) with vanishing mixed term.
This is an actual UV evaluation of the constructed
nonlinear solution, not an assumed vacuum replacement.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def radialRimChartPoint:RadialClosedChart:=⟨0,by norm_num⟩

theorem SmallActualCovariantRadialSolution.closed_background_rim_values {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    S.pair.1.1 radialRimChartPoint=0 ∧ S.spaceSlope radialRimChartPoint=0 ∧
      S.timeSlope radialRimChartPoint=0 := by
  have P:= (S.actual_slope_bounds radialRimChartPoint).1
  have A:= (S.actual_slope_bounds radialRimChartPoint).2
  change |S.spaceSlope radialRimChartPoint|≤(0:ℝ)^2/8 at P
  change |S.timeSlope radialRimChartPoint|≤(0:ℝ)^2/4 at A
  norm_num at P A
  refine ⟨?_,P,A⟩
  rw [←S.fixed_components.1]
  change (∫x in (0:ℝ)..(0:ℝ),radialClosedHeightExtension S.spaceSlope x)=0
  exact intervalIntegral.integral_same

theorem SmallActualCovariantRadialSolution.closed_radial_det_rim {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):S.closedRadialDet radialRimChartPoint=1:=by
  obtain ⟨H,P,A⟩:=S.closed_background_rim_values
  change radialCovariantDet 0 (S.pair.1.1 radialRimChartPoint) (S.spaceSlope radialRimChartPoint)
    (S.timeSlope radialRimChartPoint)=1
  rw [H,P,A,radial_covariant_det_formula]
  ring

theorem SmallActualCovariantRadialSolution.mode_kinetic_rim_values {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    S.modeJacobiCoefficient 1 1 0=1 ∧ S.modeJacobiCoefficient 3 3 0= -1 ∧ S.modeJacobiCoefficient 1 3 0=0:=by
  obtain ⟨H,P,A⟩:=S.closed_background_rim_values
  have D:=S.closed_radial_det_rim
  have T:(0:ℝ)∈Icc 0 1:=by norm_num
  have V (i j:Fin 5):S.modeJacobiCoefficient i j 0=
      S.closedScaledHessianPair (scaledNormalBasis i) (scaledNormalBasis j) radialRimChartPoint:=by
    unfold SmallActualCovariantRadialSolution.modeJacobiCoefficient SmallActualCovariantRadialSolution.actualJacobiCoefficient
    exact radial_closed_height_extension_eq _ T
  rw [V 1 1,V 3 3,V 1 3]
  change _ ∧ _ ∧ _
  unfold SmallActualCovariantRadialSolution.closedScaledHessianPair
  change ((S.closedRadialDet radialRimChartPoint*
      S.closedScaledSecondPair (scaledNormalBasis 1) (scaledNormalBasis 1) radialRimChartPoint-
        S.closedScaledFirst (scaledNormalBasis 1) radialRimChartPoint*S.closedScaledFirst (scaledNormalBasis 1) radialRimChartPoint)/
          (sqrt (S.closedRadialDet radialRimChartPoint))^3=1) ∧ _
  -- Evaluate all three using the already continuous closed real formulas.
  simp only [D]
  unfold SmallActualCovariantRadialSolution.closedScaledSecondPair SmallActualCovariantRadialSolution.closedScaledFirst
  have H0:S.pair.1.1 (0:RadialClosedChart)=0:=H
  have P0:S.spaceSlope (0:RadialClosedChart)=0:=P
  have A0:S.timeSlope (0:RadialClosedChart)=0:=A
  have D0:S.closedRadialDet (0:RadialClosedChart)=1:=D
  norm_num [scaledNormalBasis,H,P,A,D,H0,P0,A0,D0,redshift,radialRimChartPoint,ang]

theorem SmallActualCovariantRadialSolution.normalized_kinetic_inverse_rim_values {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    S.normalizedKineticInverseCoefficient 3 3 0=1 ∧
    S.normalizedKineticInverseCoefficient 1 1 0= -1 ∧
    S.normalizedKineticInverseCoefficient 1 3 0=0:=by
  obtain ⟨A,B,C⟩:=S.mode_kinetic_rim_values
  unfold SmallActualCovariantRadialSolution.normalizedKineticInverseCoefficient
    SmallActualCovariantRadialSolution.normalizedKineticDet
  rw [A,B,C]
  norm_num

theorem SmallActualCovariantRadialSolution.normalized_kinetic_inverse_rim_tendsto {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    Tendsto (S.normalizedKineticInverseCoefficient 3 3) (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    Tendsto (S.normalizedKineticInverseCoefficient 1 1) (𝓝[>] (0:ℝ)) (𝓝 (-1)) ∧
    Tendsto (S.normalizedKineticInverseCoefficient 1 3) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  obtain ⟨A,B,C⟩:=S.mode_kinetic_rim_values
  obtain ⟨R,T,M⟩:=S.normalized_kinetic_inverse_rim_values
  have D:Continuous S.normalizedKineticDet:=
    ((S.mode_jacobi_coefficient_continuous 1 1).mul (S.mode_jacobi_coefficient_continuous 3 3)).sub
      ((S.mode_jacobi_coefficient_continuous 1 3).pow 2)
  have N:S.normalizedKineticDet 0≠0:=by
    unfold SmallActualCovariantRadialSolution.normalizedKineticDet
    rw [A,B,C]
    norm_num
  have K (i j:Fin 5):ContinuousAt (S.normalizedKineticInverseCoefficient i j) 0:=
    (S.mode_jacobi_coefficient_continuous i j).continuousAt.div D.continuousAt N
  refine ⟨?_,?_,?_⟩
  · have E: Tendsto (S.normalizedKineticInverseCoefficient 3 3) (𝓝[>] (0:ℝ)) (𝓝 (S.normalizedKineticInverseCoefficient 3 3 0)):=
      (K 3 3).tendsto.mono_left nhdsWithin_le_nhds
    rwa [R] at E
  · have E: Tendsto (S.normalizedKineticInverseCoefficient 1 1) (𝓝[>] (0:ℝ)) (𝓝 (S.normalizedKineticInverseCoefficient 1 1 0)):=
      (K 1 1).tendsto.mono_left nhdsWithin_le_nhds
    rwa [T] at E
  · have E: Tendsto (S.normalizedKineticInverseCoefficient 1 3) (𝓝[>] (0:ℝ)) (𝓝 (S.normalizedKineticInverseCoefficient 1 3 0)):=
      (K 1 3).tendsto.mono_left nhdsWithin_le_nhds
    rwa [M] at E

#print axioms SmallActualCovariantRadialSolution.normalized_kinetic_inverse_rim_tendsto
end AdS4CFT3.DiskQES.Covariant
