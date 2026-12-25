import AdS4CFT3.DiskQESCovariantNormalizableRadialJets
import AdS4CFT3.DiskQESCovariantRegularRimHeight
import AdS4CFT3.DiskQESAngularRegularOptimumUVLeadingCoefficient

/-! # The actual two radial UV momentum readouts

The coupled normalizable radial conditions imply true
quadratic slope limits for spatial and temporal normals.
The nonlinear mixed-minor term tends to zero even after
the physical t⁻² factor is restored: the radial slopes
have genuine quadratic limits and the angular slopes
vanish by energy. The determinant and conformal redshift
both tend to one. Thus the actual nonlinear radial momenta
have the expected finite Taylor UV readouts.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem actual_regular_covariant_radial_uv_ratios {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A) (φ : ℝ)
    (ZP : compactChartPartialR P (0,φ)=0) (ZR : compactChartPartialR R (0,φ)=0):
    Tendsto (fun t=>P (t,φ)/t^2) (𝓝[>] (0:ℝ)) (𝓝 (iteratedDeriv 2 (fun t=>P (t,φ)) 0/2)) ∧
      Tendsto (fun t=>R (t,φ)/t^2) (𝓝[>] (0:ℝ)) (𝓝 (iteratedDeriv 2 (fun t=>R (t,φ)) 0/2)) := by
  obtain ⟨p,_,r,_,_,_⟩:=actual_regular_covariant_normal_traces H0 M
  have CP:ContDiff ℝ 2 (fun t:ℝ=>P (t,φ)):=(M.spatialRadialSmooth.of_le (by decide)).comp (contDiff_id.prodMk contDiff_const)
  have CR:ContDiff ℝ 2 (fun t:ℝ=>R (t,φ)):=(M.temporalRadialSmooth.of_le (by decide)).comp (contDiff_id.prodMk contDiff_const)
  exact ⟨actual_taylor_double_zero_quadratic_limit CP (p φ)
      ((covariant_local_chart_radial_derivative (M.spatialRadialSmooth.differentiable (by decide) (0,φ))).deriv.trans ZP),
    actual_taylor_double_zero_quadratic_limit CR (r φ)
      ((covariant_local_chart_radial_derivative (M.temporalRadialSmooth.differentiable (by decide) (0,φ))).deriv.trans ZR)⟩

set_option maxHeartbeats 500000 in
theorem actual_covariant_physical_radial_uv_readout {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {φ : ℝ} (V : φ∈Ioo (0:ℝ) (2*π))
    (ZP : compactChartPartialR P (0,φ)=0) (ZR : compactChartPartialR R (0,φ)=0):
    Tendsto (fun t=>regularSpatialMomentumR H P Q R A (t,φ)) (𝓝[>] (0:ℝ))
      (𝓝 (iteratedDeriv 2 (fun t=>P (t,φ)) 0/2)) ∧
    Tendsto (fun t=>regularTemporalMomentumR H P Q R A (t,φ)) (𝓝[>] (0:ℝ))
      (𝓝 (iteratedDeriv 2 (fun t=>R (t,φ)) 0/2)) := by
  let p:=iteratedDeriv 2 (fun t=>P (t,φ)) 0/2
  let r:=iteratedDeriv 2 (fun t=>R (t,φ)) 0/2
  obtain ⟨LP,LR⟩:=actual_regular_covariant_radial_uv_ratios H0 M φ ZP ZR
  obtain ⟨_,q,_,a,_,_⟩:=actual_regular_covariant_normal_traces H0 M
  have L0:ContinuousAt (fun t:ℝ=>(t,φ)) 0:=(continuous_id.prodMk continuous_const).continuousAt
  have LQ:Tendsto (fun t:ℝ=>Q (t,φ)) (𝓝[>] 0) (𝓝 0):=by
    have C:ContinuousAt (fun t:ℝ=>Q (t,φ)) 0:=(M.spatialAngularSmooth.continuous.continuousAt (x:=(0,φ))).comp' (f:=fun t:ℝ=>(t,φ)) L0
    simpa only [q φ] using C.tendsto.mono_left nhdsWithin_le_nhds
  have LA:Tendsto (fun t:ℝ=>A (t,φ)) (𝓝[>] 0) (𝓝 0):=by
    have C:ContinuousAt (fun t:ℝ=>A (t,φ)) 0:=(M.temporalAngularSmooth.continuous.continuousAt (x:=(0,φ))).comp' (f:=fun t:ℝ=>(t,φ)) L0
    simpa only [a φ] using C.tendsto.mono_left nhdsWithin_le_nhds
  have H1:=actual_covariant_regular_rim_redshift_one H0 M V
  have Lα:Tendsto (fun t:ℝ=>redshift (H (t,φ))) (𝓝[>] 0) (𝓝 1):=by
    have C:ContinuousAt (fun t:ℝ=>redshift (H (t,φ))) 0:=by
      unfold redshift
      exact (Real.continuous_exp.continuousAt.comp' (f:=fun t:ℝ=> -H (t,φ)) ((M.heightSmooth.continuous.continuousAt (x:=(0,φ))).comp' (f:=fun t:ℝ=>(t,φ)) L0).neg).pow 2
    simpa only [H1] using C.tendsto.mono_left nhdsWithin_le_nhds
  have DT:0<regularTemporalDeterminant H P Q R A (0,φ):=by rw [actual_regular_covariant_rim_det_one H0 M];norm_num
  have LD:Tendsto (fun t:ℝ=>sqrt (regularTemporalDeterminant H P Q R A (t,φ))) (𝓝[>] 0) (𝓝 1):=by
    have C0:=regular_covariant_det_contDiffAt_of_ang_ne M (x:=(0,φ)) (by simp [ang])
    have C:ContinuousAt (fun t:ℝ=>sqrt (regularTemporalDeterminant H P Q R A (t,φ))) 0:=
      Real.continuous_sqrt.continuousAt.comp' (f:=fun t:ℝ=>regularTemporalDeterminant H P Q R A (t,φ)) (C0.continuousAt.comp' (f:=fun t:ℝ=>(t,φ)) L0)
    simpa only [actual_regular_covariant_rim_det_one H0 M,sqrt_one] using C.tendsto.mono_left nhdsWithin_le_nhds
  have Lang:Tendsto ang (𝓝[>] (0:ℝ)) (𝓝 1):=by
    have C:ContinuousAt ang 0:=by unfold ang;fun_prop
    simpa [ang] using C.tendsto.mono_left nhdsWithin_le_nhds
  have LM:Tendsto (fun t:ℝ=>P (t,φ)/t^2*A (t,φ)-Q (t,φ)*(R (t,φ)/t^2)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [mul_zero,zero_mul,sub_zero] using (LP.mul LA).sub (LQ.mul LR)
  have LS:=((Lang.mul LP).sub ((Lα.mul LA).mul LM)).div LD (by norm_num : (1:ℝ)≠0)
  have LT:=
    (Lα.mul ((Lang.mul LR).sub (LQ.mul LM))).div LD (by norm_num : (1:ℝ)≠0)
  simp only [one_mul,mul_zero,zero_mul,sub_zero,div_one] at LS LT
  constructor
  · apply LS.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
    have D:=M.strictInterior (t,φ) T
    change (ang t*(P (t,φ)/t^2)-redshift (H (t,φ))*A (t,φ)*
      (P (t,φ)/t^2*A (t,φ)-Q (t,φ)*(R (t,φ)/t^2)))/sqrt (regularTemporalDeterminant H P Q R A (t,φ))=
      regularSpatialMomentumR H P Q R A (t,φ)
    unfold regularSpatialMomentumR spatialConjugateMomentumR minor regularTemporalDeterminant
    unfold regularTemporalDeterminant at D
    field_simp [T.1.ne',(sqrt_pos.mpr D).ne']
    <;> ring
  · apply LT.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
    have D:=M.strictInterior (t,φ) T
    change (redshift (H (t,φ))*(ang t*(R (t,φ)/t^2)-Q (t,φ)*
      (P (t,φ)/t^2*A (t,φ)-Q (t,φ)*(R (t,φ)/t^2))))/sqrt (regularTemporalDeterminant H P Q R A (t,φ))=
      regularTemporalMomentumR H P Q R A (t,φ)
    unfold regularTemporalMomentumR temporalMatrixRadial temporal11 temporal12
    field_simp [T.1.ne',(sqrt_pos.mpr D).ne']
    <;> ring

#print axioms actual_covariant_physical_radial_uv_readout
end AdS4CFT3.DiskQES.Covariant
