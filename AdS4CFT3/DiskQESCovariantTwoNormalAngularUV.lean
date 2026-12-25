import AdS4CFT3.DiskQESCovariantActualTemporalPrimitive
import AdS4CFT3.DiskQESAngularRegularInverseAngularMomentumUV

/-! # Genuine cubic angular UV order for both normals of a regular saddle

Both actual physical gradients lie in the completed periodic
gradient class. The classical curl of their regular
representatives therefore vanishes, including at the rim.
The previously derived zero first radial UV coefficients,
the actual zero radial trace and the genuine equality of
mixed derivatives force each angular slope to vanish to
cubic order. This yields finite normalizable angular
momentum readouts after dividing by the true UV coordinate.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem actual_covariant_spatial_regular_slope_model {h : ℝ→ℝ→ℝ}
    (H0 : PhysicalFiniteGraph h) (P0 : CirclePeriodicGraph h) {u : DiskEnergyHilbert}
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A):
    RegularInversePhysicalSlopeModel (diskEnergyVector H0) P Q := by
  let v:periodicPhysicalClosure H0 P0:=⟨diskEnergyVector H0,periodic_gradient_mem H0 P0 H0 P0⟩
  obtain ⟨E,F⟩:=actual_weak_temporal_graph_derivatives H0
  have PR:weakPhysicalUnweightedRadial v.1=ᵐ[diskMeasure] P:=E.trans M.spatialRadialRep
  have PA:weakPhysicalUnweightedAngular v.1=ᵐ[diskMeasure] Q:=F.trans M.spatialAngularRep
  exact ⟨M.spatialRadialSmooth.of_le (by decide),M.spatialAngularSmooth.of_le (by decide),
    M.spatialRadialPeriodic,M.spatialAngularPeriodic,
    fun t T φ=>actual_regular_closed_gradient_curl_closed H0 P0 v M.spatialRadialSmooth M.spatialAngularSmooth
      M.spatialRadialPeriodic M.spatialAngularPeriodic PR PA T φ,PR,PA⟩

theorem actual_covariant_two_normal_angular_cubic_bounds {h : ℝ→ℝ→ℝ}
    (H0 : PhysicalFiniteGraph h) (P0 : CirclePeriodicGraph h) (u : periodicPhysicalClosure H0 P0)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A)
    (ZP : ∀φ,compactChartPartialR P (0,φ)=0) (ZR : ∀φ,compactChartPartialR R (0,φ)=0):
    (∃m≥0,∀t∈Icc (0:ℝ) 1,∀φ,|Q (t,φ)|≤m*t^3) ∧
    (∃m≥0,∀t∈Icc (0:ℝ) 1,∀φ,|A (t,φ)|≤m*t^3) :=
  ⟨actual_regular_inverse_angular_cubic_bound (actual_covariant_spatial_regular_slope_model H0 P0 M) M.spatialRadialSmooth ZP,
    actual_regular_inverse_angular_cubic_bound (actual_covariant_temporal_regular_slope_model H0 P0 u M) M.temporalRadialSmooth ZR⟩

theorem actual_covariant_two_normal_angular_uv_coefficients {h : ℝ→ℝ→ℝ}
    (H0 : PhysicalFiniteGraph h) (P0 : CirclePeriodicGraph h) (u : periodicPhysicalClosure H0 P0)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A)
    (ZP : ∀φ,compactChartPartialR P (0,φ)=0) (ZR : ∀φ,compactChartPartialR R (0,φ)=0) (φ : ℝ):
    Tendsto (fun t=>Q (t,φ)/t^3) (𝓝[>] (0:ℝ)) (𝓝 (iteratedDeriv 3 (fun t=>Q (t,φ)) 0/6)) ∧
    Tendsto (fun t=>A (t,φ)/t^3) (𝓝[>] (0:ℝ)) (𝓝 (iteratedDeriv 3 (fun t=>A (t,φ)) 0/6)) := by
  obtain ⟨⟨m,M0,Hm⟩,⟨n,N0,Hn⟩⟩:=actual_covariant_two_normal_angular_cubic_bounds H0 P0 u M ZP ZR
  have CQ:ContDiff ℝ 3 (fun t:ℝ=>Q (t,φ)):=M.spatialAngularSmooth.comp (contDiff_id.prodMk contDiff_const)
  have CA:ContDiff ℝ 3 (fun t:ℝ=>A (t,φ)):=M.temporalAngularSmooth.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨Q0,Q1,Q2⟩:=actual_cubic_rim_bound_first_two_jets_zero CQ M0 (fun t T=>Hm t T φ)
  obtain ⟨A0,A1,A2⟩:=actual_cubic_rim_bound_first_two_jets_zero CA N0 (fun t T=>Hn t T φ)
  exact ⟨actual_taylor_triple_zero_cubic_limit CQ Q0 Q1 Q2,actual_taylor_triple_zero_cubic_limit CA A0 A1 A2⟩

set_option maxHeartbeats 500000 in
theorem actual_covariant_angular_uv_momentum_readouts {h : ℝ→ℝ→ℝ}
    (H0 : PhysicalFiniteGraph h) (P0 : CirclePeriodicGraph h) (u : periodicPhysicalClosure H0 P0)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A)
    (ZP : ∀φ,compactChartPartialR P (0,φ)=0) (ZR : ∀φ,compactChartPartialR R (0,φ)=0)
    {φ : ℝ} (V : φ∈Ioo (0:ℝ) (2*π)):
    Tendsto (fun t=>regularSpatialMomentumA H P Q R A (t,φ)/t) (𝓝[>] (0:ℝ))
      (𝓝 (iteratedDeriv 3 (fun t=>Q (t,φ)) 0/6)) ∧
    Tendsto (fun t=>regularTemporalMomentumA H P Q R A (t,φ)/t) (𝓝[>] (0:ℝ))
      (𝓝 (iteratedDeriv 3 (fun t=>A (t,φ)) 0/6)) := by
  obtain ⟨LQ,LA⟩:=actual_covariant_two_normal_angular_uv_coefficients H0 P0 u M ZP ZR φ
  obtain ⟨p,_,r,_,_,_⟩:=actual_regular_covariant_normal_traces H0 M
  have L0:ContinuousAt (fun t:ℝ=>(t,φ)) 0:=(continuous_id.prodMk continuous_const).continuousAt
  have LP:Tendsto (fun t:ℝ=>P (t,φ)) (𝓝[>] 0) (𝓝 0):=by
    have C:ContinuousAt (fun t:ℝ=>P (t,φ)) 0:=(M.spatialRadialSmooth.continuous.continuousAt (x:=(0,φ))).comp' (f:=fun t:ℝ=>(t,φ)) L0
    simpa only [p φ] using C.tendsto.mono_left nhdsWithin_le_nhds
  have LR:Tendsto (fun t:ℝ=>R (t,φ)) (𝓝[>] 0) (𝓝 0):=by
    have C:ContinuousAt (fun t:ℝ=>R (t,φ)) 0:=(M.temporalRadialSmooth.continuous.continuousAt (x:=(0,φ))).comp' (f:=fun t:ℝ=>(t,φ)) L0
    simpa only [r φ] using C.tendsto.mono_left nhdsWithin_le_nhds
  have H1:=actual_covariant_regular_rim_redshift_one H0 M V
  have Lα:Tendsto (fun t:ℝ=>redshift (H (t,φ))) (𝓝[>] 0) (𝓝 1):=by
    have C:ContinuousAt (fun t:ℝ=>redshift (H (t,φ))) 0:=by
      unfold redshift
      exact (Real.continuous_exp.continuousAt.comp' (f:=fun t:ℝ=> -H (t,φ)) ((M.heightSmooth.continuous.continuousAt (x:=(0,φ))).comp' (f:=fun t:ℝ=>(t,φ)) L0).neg).pow 2
    simpa only [H1] using C.tendsto.mono_left nhdsWithin_le_nhds
  have LD:Tendsto (fun t:ℝ=>sqrt (regularTemporalDeterminant H P Q R A (t,φ))) (𝓝[>] 0) (𝓝 1):=by
    have C0:=regular_covariant_det_contDiffAt_of_ang_ne M (x:=(0,φ)) (by simp [ang])
    have C:ContinuousAt (fun t:ℝ=>sqrt (regularTemporalDeterminant H P Q R A (t,φ))) 0:=
      Real.continuous_sqrt.continuousAt.comp' (f:=fun t:ℝ=>regularTemporalDeterminant H P Q R A (t,φ))
        (C0.continuousAt.comp' (f:=fun t:ℝ=>(t,φ)) L0)
    simpa only [actual_regular_covariant_rim_det_one H0 M,sqrt_one] using C.tendsto.mono_left nhdsWithin_le_nhds
  have Lang:Tendsto ang (𝓝[>] (0:ℝ)) (𝓝 1):=by
    have C:ContinuousAt ang 0:=by unfold ang;fun_prop
    simpa [ang] using C.tendsto.mono_left nhdsWithin_le_nhds
  have LM:Tendsto (fun t:ℝ=>P (t,φ)*(A (t,φ)/t^3)-(Q (t,φ)/t^3)*R (t,φ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [mul_zero,zero_mul,sub_zero] using (LP.mul LA).sub (LQ.mul LR)
  have LS:=((LQ.div Lang (by norm_num : (1:ℝ)≠0)).add ((Lα.mul LR).mul LM)).div LD (by norm_num : (1:ℝ)≠0)
  have LT:=(Lα.mul ((LA.div Lang (by norm_num : (1:ℝ)≠0)).add (LP.mul LM))).div LD (by norm_num : (1:ℝ)≠0)
  simp only [one_mul,mul_zero,zero_mul,add_zero,div_one] at LS LT
  constructor
  · apply LS.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
    have D:=M.strictInterior (t,φ) T
    change ((Q (t,φ)/t^3)/ang t+redshift (H (t,φ))*R (t,φ)*(P (t,φ)*(A (t,φ)/t^3)-Q (t,φ)/t^3*R (t,φ)))/sqrt (regularTemporalDeterminant H P Q R A (t,φ))=
      regularSpatialMomentumA H P Q R A (t,φ)/t
    unfold regularSpatialMomentumA spatialConjugateMomentumA minor regularTemporalDeterminant
    unfold regularTemporalDeterminant at D
    field_simp [T.1.ne',(ang_pos T).ne',(sqrt_pos.mpr D).ne']
    <;> ring
  · apply LT.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
    have D:=M.strictInterior (t,φ) T
    change redshift (H (t,φ))*((A (t,φ)/t^3)/ang t+P (t,φ)*(P (t,φ)*(A (t,φ)/t^3)-Q (t,φ)/t^3*R (t,φ)))/sqrt (regularTemporalDeterminant H P Q R A (t,φ))=
      regularTemporalMomentumA H P Q R A (t,φ)/t
    unfold regularTemporalMomentumA temporalMatrixAngular temporal22 temporal12
    field_simp [T.1.ne',(ang_pos T).ne',(sqrt_pos.mpr D).ne']
    <;> ring

#print axioms actual_covariant_angular_uv_momentum_readouts
end AdS4CFT3.DiskQES.Covariant
