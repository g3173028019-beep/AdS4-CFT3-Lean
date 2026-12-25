import AdS4CFT3.DiskQESCovariantRadialJacobiAxisFluxRigidity

/-! # Actual coupled zero-frequency normal flux at the axis

With zero angular frequency both reconstructed normal
fluxes have globally L² driving functions. Their exact
interior integrated flux relations therefore imply finite
axis limits. Full inverse-radial-weight physical energy
forces both limits to vanish; both fluxes are exactly
the negative true tail integrals of their original
spatial/time lower-order state forcing. This is derived
from the actual coupled Lorentzian geometry, not imposed
as an axis boundary premise.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.zero_mode_axis_flux_tails {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 0 β) (S.jacobiHeightRadialMoment u 0 0 β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 0 β) (S.jacobiHeightRadialMoment u 1 0 β) w):
    Tendsto (S.classicalModeSpatialFlux v w) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (S.classicalModeTemporalFlux v w) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    (∀r∈Ioo (0:ℝ) 1,S.classicalModeSpatialFlux v w r=
      -(∫t in r..1,S.jacobiSpatialModeForce u 0 β t+weakPointwiseCosMoment F 0 β t)) ∧
    (∀r∈Ioo (0:ℝ) 1,S.classicalModeTemporalFlux v w r= -(∫t in r..1,weakPointwiseCosMoment J 0 β t)):=by
  letI:IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)):=by infer_instance
  let G:=fun t=>S.jacobiSpatialModeForce u 0 β t+weakPointwiseCosMoment F 0 β t
  let K:=fun t=>S.jacobiTemporalModeForce u 0 β t+weakPointwiseCosMoment J 0 β t
  obtain ⟨GI,KI⟩:=S.zero_mode_rhs_memLp u F J β
  have IG:IntervalIntegrable G volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (GI.integrable (by norm_num))
  have IK:IntervalIntegrable K volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (KI.integrable (by norm_num))
  have PG:∀ r s : ℝ, 0 < r → r ≤ s → s < 1 →S.classicalModeSpatialFlux v w s-S.classicalModeSpatialFlux v w r=
      ∫t in r..s,G t:=fun r s R RS T=>(S.classical_mode_flux_integral u F J E 0 β V W R RS T).1
  have QK:∀ r s : ℝ, 0 < r → r ≤ s → s < 1 →S.classicalModeTemporalFlux v w s-S.classicalModeTemporalFlux v w r=
      ∫t in r..s,K t:=fun r s R RS T=>(S.classical_mode_flux_integral u F J E 0 β V W R RS T).2
  obtain ⟨PC,QC⟩:=S.classical_mode_flux_continuous V.C1 W.C1
  obtain ⟨PI,QI⟩:=S.classical_mode_flux_inverse_weight_energy u 0 β V W
  obtain ⟨lp,LP⟩:=actual_integral_flux_axis_limit IG PG
  obtain ⟨lq,LQ⟩:=actual_integral_flux_axis_limit IK QK
  have P0:=actual_inverse_radial_energy_axis_limit_zero PC PI LP
  have Q0:=actual_inverse_radial_energy_axis_limit_zero QC QI LQ
  rw [P0] at LP
  rw [Q0] at LQ
  refine ⟨LP,LQ,?_,?_⟩
  · intro r R
    exact actual_radial_flux_axis_tail_identity IG PG LP R
  · intro r R
    have Y:=actual_radial_flux_axis_tail_identity IK QK LQ R
    change S.classicalModeTemporalFlux v w r= -(∫t in r..1,S.jacobiTemporalModeForce u 0 β t+
      weakPointwiseCosMoment J 0 β t) at Y
    simpa only [S.zero_mode_temporal_force_zero,Pi.zero_apply,zero_add] using Y

theorem SmallActualCovariantRadialSolution.actual_state_jacobi_zero_mode_axis_flux {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F J:DiskGradientL2) (β:ℝ):
    let u:=S.stateJacobiResponse F J
    ∃v w:ℝ→ℝ,
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 0 β) (S.jacobiHeightRadialMoment u 0 0 β) v ∧
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 0 β) (S.jacobiHeightRadialMoment u 1 0 β) w ∧
      Tendsto (S.classicalModeSpatialFlux v w) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
      Tendsto (S.classicalModeTemporalFlux v w) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
      (∀r∈Ioo (0:ℝ) 1,S.classicalModeSpatialFlux v w r=
        -(∫t in r..1,S.jacobiSpatialModeForce u 0 β t+weakPointwiseCosMoment F 0 β t)) ∧
      (∀r∈Ioo (0:ℝ) 1,S.classicalModeTemporalFlux v w r= -(∫t in r..1,weakPointwiseCosMoment J 0 β t)):=by
  dsimp only
  let u:=S.stateJacobiResponse F J
  have E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0:=by
    intro z
    change S.physicalJacobiPair (S.stateJacobiResponse F J) z+S.stateJacobiWork F J z=0
    rw [S.state_jacobi_physical_work,neg_add_cancel]
  obtain ⟨v,V⟩:=S.global_actual_normal_jacobi_height_mode u F J E 0 0 β
  obtain ⟨w,W⟩:=S.global_actual_normal_jacobi_height_mode u F J E 1 0 β
  exact ⟨v,w,V,W,S.zero_mode_axis_flux_tails u F J E β V W⟩

#print axioms SmallActualCovariantRadialSolution.actual_state_jacobi_zero_mode_axis_flux
end AdS4CFT3.DiskQES.Covariant
