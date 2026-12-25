import AdS4CFT3.DiskQESCovariantRadialJacobiModeClassicalForce

/-! # Strong original coupled radial flux Euler equation

The original nonlinear-background area force evaluated in
the actual global mode profiles is continuous. When the
supplied actual measured state-source moments admit
continuous representatives on the physical interior,
the true global interval flux balance differentiates by
ordinary FTC to the exact pointwise coupled radial
flux Euler system. No continuity is inferred for
arbitrary L² QFT data.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem actual_local_flux_FTC {P G:ℝ→ℝ}
    (C:ContinuousOn G (Ioo (0:ℝ) 1))
    (D : ∀ r s : ℝ, 0 < r → r ≤ s → s < 1 → P s - P r = (∫x in r..s,G x))
    {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    HasDerivAt P (G t) t:=by
  let r:=t/2
  have R:0<r:=by dsimp [r];linarith only [T.1]
  have RT:r<t:=by dsimp [r];linarith only [T.1]
  have K:Icc r t⊆Ioo (0:ℝ) 1:=fun x X=>⟨R.trans_le X.1,X.2.trans_lt T.2⟩
  have I:IntervalIntegrable G volume r t:=(C.mono K).intervalIntegrable_of_Icc RT.le
  have GC:ContinuousAt G t:=C.continuousAt (Ioo_mem_nhds T.1 T.2)
  have M:=ContinuousOn.stronglyMeasurableAtFilter (μ:=volume) isOpen_Ioo C t T
  have H:= (intervalIntegral.integral_hasDerivAt_right I M GC).const_add (P r)
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds RT T.2] with x X
  have E:=D r x R X.1.le X.2
  linarith only [E]

theorem SmallActualCovariantRadialSolution.classical_mode_strong_flux {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0) (q:ℕ) (β:ℝ) {v w f g:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w)
    (FC:ContinuousOn f (Ioo (0:ℝ) 1)) (GC:ContinuousOn g (Ioo (0:ℝ) 1))
    (FA:weakPointwiseCosMoment F q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f)
    (GA:weakPointwiseCosMoment J q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] g)
    {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    HasDerivAt (S.classicalModeSpatialFlux v w) (S.classicalModeSpatialForce q v w t+f t) t ∧
    HasDerivAt (S.classicalModeTemporalFlux v w) (S.classicalModeTemporalForce q v w t+g t) t := by
  obtain ⟨A,B⟩:=S.actual_classical_mode_forces_ae u q β V W
  obtain ⟨C,D⟩:=S.classical_mode_forces_continuous q V.C1 W.C1
  have A0:∀ᵐx ∂volume,x∈Ioo (0:ℝ) 1→
      S.jacobiSpatialModeForce u q β x+weakPointwiseCosMoment F q β x=
        S.classicalModeSpatialForce q v w x+f x:=
    (ae_restrict_iff' measurableSet_Ioo).mp (A.add FA)
  have B0:∀ᵐx ∂volume,x∈Ioo (0:ℝ) 1→
      S.jacobiTemporalModeForce u q β x+weakPointwiseCosMoment J q β x=
        S.classicalModeTemporalForce q v w x+g x:=
    (ae_restrict_iff' measurableSet_Ioo).mp (B.add GA)
  constructor
  · apply actual_local_flux_FTC (C.add FC) _ T
    intro r s R RS S0
    have L: S.classicalModeSpatialFlux v w s-S.classicalModeSpatialFlux v w r=
        ∫x in r..s,S.jacobiSpatialModeForce u q β x+weakPointwiseCosMoment F q β x:=
      (S.classical_mode_flux_integral u F J E q β V W R RS S0).1
    rw [L]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [A0] with x X T0
    rw [uIoc_of_le RS] at T0
    exact X ⟨R.trans T0.1,T0.2.trans_lt S0⟩
  · apply actual_local_flux_FTC (D.add GC) _ T
    intro r s R RS S0
    have L:S.classicalModeTemporalFlux v w s-S.classicalModeTemporalFlux v w r=
        ∫x in r..s,S.jacobiTemporalModeForce u q β x+weakPointwiseCosMoment J q β x:=
      (S.classical_mode_flux_integral u F J E q β V W R RS S0).2
    rw [L]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [B0] with x X T0
    rw [uIoc_of_le RS] at T0
    exact X ⟨R.trans T0.1,T0.2.trans_lt S0⟩

#print axioms SmallActualCovariantRadialSolution.classical_mode_strong_flux
end AdS4CFT3.DiskQES.Covariant
