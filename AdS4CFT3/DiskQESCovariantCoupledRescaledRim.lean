import AdS4CFT3.DiskQESCovariantLocalRescaledRimEuler
import AdS4CFT3.DiskQESCovariantRegularRescaledCurrents

/-! # Coupled strong normal equations force the linear UV momentum jet to vanish

For the actual regular coupled covariant saddle, the two
physical Euler equations become regular rescaled equations
with only the prescribed normalizable t⁻¹ first-order terms.
The spatial rescaled height source is truly the finite
redshift temporal quadratic and vanishes at the UV rim,
as does the t²-scaled prescribed state source. Hence each
actual radial rescaled normal momentum has zero first UV
derivative. This uses the actual full nonlinear equations,
not an expansion in small time deformation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem actual_covariant_coupled_rescaled_euler {H P Q R A Fs Ft : ℝ×ℝ→ℝ}
    {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert} (M : RegularTemporalChartModel h u H P Q R A)
    {t φ : ℝ} (T : t∈Ioo (0:ℝ) 1) (epsS epsT : ℝ)
    (ES : deriv (fun s=>regularSpatialMomentumR H P Q R A (s,φ)) t+
      deriv (fun η=>regularSpatialMomentumA H P Q R A (t,η)) φ=
      regularSpatialHeightForce H P Q R A (t,φ)+epsS*Fs (t,φ))
    (ET : deriv (fun s=>regularTemporalMomentumR H P Q R A (s,φ)) t+
      deriv (fun η=>regularTemporalMomentumA H P Q R A (t,η)) φ= -epsT*Ft (t,φ)):
    (compactChartPartialR (rescaledSpatialR H P Q R A) (t,φ)-
      2*rescaledSpatialR H P Q R A (t,φ)/t+
      compactChartPartialA (rescaledSpatialA H P Q R A) (t,φ)=rescaledHeightForce H P Q R A (t,φ)+t^2*epsS*Fs (t,φ)) ∧
    (compactChartPartialR (rescaledTemporalR H P Q R A) (t,φ)-
      2*rescaledTemporalR H P Q R A (t,φ)/t+
      compactChartPartialA (rescaledTemporalA H P Q R A) (t,φ)=t^2*(-epsT*Ft (t,φ))) := by
  obtain ⟨sr,sa,tr,ta,_⟩:=regular_covariant_rescaled_currents_contDiffAt M (x:=(t,φ)) (ang_pos T).ne' (M.strictInterior (t,φ) T)
  have DS:=covariant_local_rescaled_divergence T.1 (sr.differentiableAt (by decide)) (sa.differentiableAt (by decide))
  have DT:=covariant_local_rescaled_divergence T.1 (tr.differentiableAt (by decide)) (ta.differentiableAt (by decide))
  have J1:(fun s=>regularSpatialMomentumR H P Q R A (s,φ))=(fun s=>rescaledSpatialR H P Q R A (s,φ)/s^2):=
    funext fun s=>(regular_covariant_currents_rescale_exact H P Q R A (s,φ)).1
  have J2:(fun η=>regularSpatialMomentumA H P Q R A (t,η))=(fun η=>rescaledSpatialA H P Q R A (t,η)/t^2):=
    funext fun η=>(regular_covariant_currents_rescale_exact H P Q R A (t,η)).2.1
  have J3:(fun s=>regularTemporalMomentumR H P Q R A (s,φ))=(fun s=>rescaledTemporalR H P Q R A (s,φ)/s^2):=
    funext fun s=>(regular_covariant_currents_rescale_exact H P Q R A (s,φ)).2.2.1
  have J4:(fun η=>regularTemporalMomentumA H P Q R A (t,η))=(fun η=>rescaledTemporalA H P Q R A (t,η)/t^2):=
    funext fun η=>(regular_covariant_currents_rescale_exact H P Q R A (t,η)).2.2.2.1
  rw [←J1,←J2,ES,(regular_covariant_currents_rescale_exact H P Q R A (t,φ)).2.2.2.2] at DS
  rw [←J3,←J4,ET] at DT
  refine ⟨?_,DT.symm⟩
  rw [←DS]
  field_simp [T.1.ne']
  <;> ring

set_option maxHeartbeats 600000 in
theorem actual_covariant_coupled_uv_linear_rescaled_zero {H P Q R A Fs Ft : ℝ×ℝ→ℝ}
    {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h) {u : DiskEnergyHilbert}
    (M : RegularTemporalChartModel h u H P Q R A) (CS : Continuous Fs) (CT : Continuous Ft)
    (epsS epsT φ : ℝ)
    (ES : ∀t∈Ioo (0:ℝ) 1,
      deriv (fun s=>regularSpatialMomentumR H P Q R A (s,φ)) t+
        deriv (fun η=>regularSpatialMomentumA H P Q R A (t,η)) φ=
        regularSpatialHeightForce H P Q R A (t,φ)+epsS*Fs (t,φ))
    (ET : ∀t∈Ioo (0:ℝ) 1,
      deriv (fun s=>regularTemporalMomentumR H P Q R A (s,φ)) t+
        deriv (fun η=>regularTemporalMomentumA H P Q R A (t,η)) φ= -epsT*Ft (t,φ)):
    compactChartPartialR (rescaledSpatialR H P Q R A) (0,φ)=0 ∧
      compactChartPartialR (rescaledTemporalR H P Q R A) (0,φ)=0 := by
  have D0:0<regularTemporalDeterminant H P Q R A (0,φ):=by
    rw [actual_regular_covariant_rim_det_one H0 M φ];norm_num
  obtain ⟨sr,sa,tr,ta,hf⟩:=regular_covariant_rescaled_currents_contDiffAt M (x:=(0,φ)) (by simp [ang]) D0
  have Z0:=actual_regular_covariant_rescaled_rim_zero H0 M
  have L0:ContinuousAt (fun t:ℝ=>(t,φ)) 0:=(continuous_id.prodMk continuous_const).continuousAt
  have FT:Tendsto (fun t:ℝ=>t^2*(-epsT*Ft (t,φ))) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have C:ContinuousAt (fun t:ℝ=>t^2*(-epsT*Ft (t,φ))) 0:=
      (continuous_id.continuousAt.pow 2).mul (continuousAt_const.mul (ContinuousAt.comp' (f:=fun t:ℝ=>(t,φ)) CT.continuousAt L0))
    simpa using C.tendsto.mono_left nhdsWithin_le_nhds
  have FS:Tendsto (fun t:ℝ=>rescaledHeightForce H P Q R A (t,φ)+t^2*epsS*Fs (t,φ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have C:ContinuousAt (fun t:ℝ=>rescaledHeightForce H P Q R A (t,φ)+t^2*epsS*Fs (t,φ)) 0:=
      (ContinuousAt.comp' (f:=fun t:ℝ=>(t,φ)) hf.continuousAt L0).add (((continuous_id.continuousAt.pow 2).mul continuousAt_const).mul (ContinuousAt.comp' (f:=fun t:ℝ=>(t,φ)) CS.continuousAt L0))
    simpa only [(Z0 φ).2.2.2.2,zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero] using C.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · apply covariant_local_rim_rescaled_derivative_zero φ (sr.of_le (by decide)) (sa.of_le (by decide))
      (Z0 φ).1 (fun η=>(Z0 η).2.1) FS
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
    exact (actual_covariant_coupled_rescaled_euler M T epsS epsT (ES t T) (ET t T)).1
  · apply covariant_local_rim_rescaled_derivative_zero φ (tr.of_le (by decide)) (ta.of_le (by decide))
      (Z0 φ).2.2.1 (fun η=>(Z0 η).2.2.2.1) FT
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
    exact (actual_covariant_coupled_rescaled_euler M T epsS epsT (ES t T) (ET t T)).2

#print axioms actual_covariant_coupled_uv_linear_rescaled_zero
end AdS4CFT3.DiskQES.Covariant
