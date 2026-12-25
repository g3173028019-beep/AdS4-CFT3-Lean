import AdS4CFT3.DiskQESCovariantRadialJacobiRimAngularIntegrability

/-! # Every actual coupled Jacobi mode has a true normalizable UV coefficient

The exact angular force, including mixed normal terms,
is genuinely L¹ at the conformal rim by the actual
physical Hardy height bound. The remaining normalized
height force and supplied state source moments are
L². Hence the true physical global flux law gives a
finite UV momentum for *every* integer frequency and
phase, without assuming state angular smoothness.
The verified normalized kinetic rim limit and quadratic
height coupling order then force the actual correctly
signed t² slope and cubic normalizable height limits.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.actual_mode_rim_rhs_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (q:ℕ) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w):
    IntervalIntegrable (fun t=>S.jacobiSpatialModeForce u q β t+weakPointwiseCosMoment F q β t) volume 0 (1/2) ∧
    IntervalIntegrable (fun t=>S.jacobiTemporalModeForce u q β t+weakPointwiseCosMoment J q β t) volume 0 (1/2):=by
  letI:IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)):=by infer_instance
  have X:Ioo (0:ℝ) (1/2)⊆Ioo (0:ℝ) 1:=fun t T=>⟨T.1,T.2.trans (by norm_num)⟩
  obtain ⟨A,B⟩:=S.actual_mode_angular_height_force_exact u q β V W
  have A0:S.jacobiSpatialModeForce u q β=ᵐ[volume.restrict (Ioo (0:ℝ) (1/2))]
      fun t=>S.modeBasisCosMoment u q β 0 t+S.classicalModeAngularHeightForce q 2 v w t:=
    ae_mono (Measure.restrict_mono X le_rfl) A
  have B0:S.jacobiTemporalModeForce u q β=ᵐ[volume.restrict (Ioo (0:ℝ) (1/2))]
      S.classicalModeAngularHeightForce q 4 v w:=ae_mono (Measure.restrict_mono X le_rfl) B
  have IC:IntegrableOn (S.modeBasisCosMoment u q β 0) (Ioo (0:ℝ) 1) volume:=
    (S.mode_basis_cos_moment_memLp u q β 0).integrable (by norm_num)
  have IS:=S.classical_mode_angular_force_rim_integrable u q β V W 2
  have IT:=S.classical_mode_angular_force_rim_integrable u q β V W 4
  have GS:IntegrableOn (S.jacobiSpatialModeForce u q β) (Ioo (0:ℝ) (1/2)) volume:=((IC.mono_set X).add IS).congr A0.symm
  have GT:IntegrableOn (S.jacobiTemporalModeForce u q β) (Ioo (0:ℝ) (1/2)) volume:=IT.congr B0.symm
  have IF:IntegrableOn (weakPointwiseCosMoment F q β) (Ioo (0:ℝ) 1) volume:=
    actual_global_cos_moment_integrable (Lp.memLp F) q β
  have IJ:IntegrableOn (weakPointwiseCosMoment J q β) (Ioo (0:ℝ) 1) volume:=
    actual_global_cos_moment_integrable (Lp.memLp J) q β
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ)≤1/2)).2 (GS.add (IF.mono_set X)),
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ)≤1/2)).2 (GT.add (IJ.mono_set X))⟩

theorem SmallActualCovariantRadialSolution.actual_mode_uv_flux_limits {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0) (q:ℕ) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w):
    ∃p j:ℝ,Tendsto (S.classicalModeSpatialFlux v w) (𝓝[>] (0:ℝ)) (𝓝 p) ∧
      Tendsto (S.classicalModeTemporalFlux v w) (𝓝[>] (0:ℝ)) (𝓝 j):=by
  obtain ⟨IS,IT⟩:=S.actual_mode_rim_rhs_integrable u F J q β V W
  obtain ⟨p,P⟩:=actual_integral_flux_rim_limit (by norm_num : (0:ℝ)<1/2) IS (fun r s R RS T=>
    (S.classical_mode_flux_integral u F J E q β V W R RS (T.trans (by norm_num))).1)
  obtain ⟨j,J0⟩:=actual_integral_flux_rim_limit (by norm_num : (0:ℝ)<1/2) IT (fun r s R RS T=>
    (S.classical_mode_flux_integral u F J E q β V W R RS (T.trans (by norm_num))).2)
  exact ⟨p,j,P,J0⟩

theorem SmallActualCovariantRadialSolution.actual_mode_uv_normalizable_coefficients {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0) (q:ℕ) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w):
    ∃p j:ℝ,Tendsto (S.classicalModeSpatialFlux v w) (𝓝[>] (0:ℝ)) (𝓝 p) ∧
      Tendsto (S.classicalModeTemporalFlux v w) (𝓝[>] (0:ℝ)) (𝓝 j) ∧
      Tendsto (fun t=>deriv v t/t^2) (𝓝[>] (0:ℝ)) (𝓝 p) ∧
      Tendsto (fun t=>deriv w t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (-j)) ∧
      Tendsto (fun t=>v t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (p/3)) ∧
      Tendsto (fun t=>w t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (-j/3)):=by
  obtain ⟨p,j,P,Q⟩:=S.actual_mode_uv_flux_limits u F J E q β V W
  obtain ⟨_,_,_,_,V0⟩:=S.global_actual_jacobi_height_mode_energy u 0 q β V
  obtain ⟨_,_,_,_,W0⟩:=S.global_actual_jacobi_height_mode_energy u 1 q β W
  obtain ⟨L,M⟩:=S.actual_mode_height_rim_slope_limits v w V0 P Q
  exact ⟨p,j,P,Q,L,M,actual_cubic_uv_from_scaled_slope (fun t T=>(V.C1 t T).1) V0 L,
    actual_cubic_uv_from_scaled_slope (fun t T=>(W.C1 t T).1) W0 M⟩

theorem SmallActualCovariantRadialSolution.actual_state_jacobi_all_mode_uv {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F J:DiskGradientL2) (q:ℕ) (β:ℝ):
    let u:=S.stateJacobiResponse F J
    ∃v w:ℝ→ℝ,∃p j:ℝ,
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v ∧
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w ∧
      Tendsto (S.classicalModeSpatialFlux v w) (𝓝[>] (0:ℝ)) (𝓝 p) ∧
      Tendsto (S.classicalModeTemporalFlux v w) (𝓝[>] (0:ℝ)) (𝓝 j) ∧
      Tendsto (fun t=>deriv v t/t^2) (𝓝[>] (0:ℝ)) (𝓝 p) ∧
      Tendsto (fun t=>deriv w t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (-j)) ∧
      Tendsto (fun t=>v t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (p/3)) ∧
      Tendsto (fun t=>w t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (-j/3)):=by
  dsimp only
  let u:=S.stateJacobiResponse F J
  have E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0:=by
    intro z
    change S.physicalJacobiPair (S.stateJacobiResponse F J) z+S.stateJacobiWork F J z=0
    rw [S.state_jacobi_physical_work,neg_add_cancel]
  obtain ⟨v,V⟩:=S.global_actual_normal_jacobi_height_mode u F J E 0 q β
  obtain ⟨w,W⟩:=S.global_actual_normal_jacobi_height_mode u F J E 1 q β
  obtain ⟨p,j,P,Q⟩:=S.actual_mode_uv_normalizable_coefficients u F J E q β V W
  exact ⟨v,w,p,j,V,W,P,Q⟩

#print axioms SmallActualCovariantRadialSolution.actual_state_jacobi_all_mode_uv
end AdS4CFT3.DiskQES.Covariant
