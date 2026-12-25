import AdS4CFT3.DiskQESAngularInfinitePhysicalCubicCurrent
import AdS4CFT3.DiskQESAngularPhysicalSinglePhaseGraph
import AdS4CFT3.DiskQESAngularWeakFourierWeightedBounds
import AdS4CFT3.DiskQESAngularWeakPhysicalCurrentWork

/-!
# Actual measured weak gradient pairing with a reconstructed classical mode
If a genuine classical phase mode's height and slope agree
a.e. with the complete periodic weak height and radial
moments, its real physical gradient pairing with that
weak vector is exactly the literal radial modal energy.
The proof uses actual source-independent L² work
integrability and Fubini, and the already verified
full-circle angular weak derivative. Together with the
π normalization of an actual positive-mode graph, this
is the orthogonal projection relation needed for genuine
energy-norm reconstruction by actual finite physical graphs.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_weak_single_phase_pairing {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) {u : DiskEnergyHilbert}
    (U : u∈periodicPhysicalClosure H P) {q : ℕ} {F v : ℝ→ℝ} (G : MixedPhysicalModeResponse q F v)
    (β : ℝ)
    (V : v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment
      (physicalClosureHeight H (periodic_gradient_closure_le H P U)) q β)
    (D : deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q β):
    inner ℝ (diskEnergyVector (single_phase_graph_physical G β)) u=actualModeEnergy q v := by
  let g:=singlePhaseModeGraph q β v
  have G0:PhysicalFiniteGraph g:=single_phase_graph_physical G β
  let r:=fun x:ℝ×ℝ=>radialWeight x.1*weakUnweightedR u x*measuredGraphR g x
  let a:=fun x:ℝ×ℝ=>angularWeight x.1*weakUnweightedA u x*measuredGraphA g x
  have IR:Integrable r diskMeasure:=weak_radial_current_work_integrable u G0
  have IA:Integrable a diskMeasure:=weak_angular_current_work_integrable u G0
  rw [←weak_unweighted_cross_actual_graph G0 u]
  have E:(fun x=>fullCross (measuredGraphR g) (measuredGraphA g) (weakUnweightedR u) (weakUnweightedA u) x)=
      fun x=>r x+a x:=by funext x;unfold fullCross crossDensity r a;ring
  rw [E,integral_add IR IA]
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=volume.restrict (Ioc (0:ℝ) (2*π))
  have RI:Integrable r (μ.prod ν):=IR
  have AI:Integrable a (μ.prod ν):=IA
  change (∫x,r x ∂μ.prod ν)+(∫x,a x ∂μ.prod ν)=_
  rw [integral_prod _ RI,integral_prod _ AI]
  have X:(∫t,(∫φ,r (t,φ) ∂ν) ∂μ)=∫t,radialWeight t*(deriv v t)^2 ∂μ:=by
    apply integral_congr_ae
    filter_upwards [D,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T X
    have J:(∫φ,r (t,φ) ∂ν)=radialWeight t*(deriv v t)*weakPointwiseCosMoment (weakUnweightedR u) q β t:=by
      unfold weakPointwiseCosMoment ν
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun φ=>by
        change radialWeight t*weakUnweightedR u (t,φ)*graphRadial g t φ=
          radialWeight t*deriv v t*(weakUnweightedR u (t,φ)*cos ((q:ℝ)*φ+β))
        rw [single_phase_graph_actual_radial G β X φ]
        ring
    rw [J,←T]
    ring
  have M:=actual_periodic_angular_moment_ae H P U q β
  have Y:(∫t,(∫φ,a (t,φ) ∂ν) ∂μ)=∫t,(q:ℝ)^2*angularWeight t*(v t)^2 ∂μ:=by
    apply integral_congr_ae
    filter_upwards [V,M] with t T X
    have J:(∫φ,a (t,φ) ∂ν)=(-(q:ℝ))*angularWeight t*v t*weakPointwiseSinMoment (weakUnweightedA u) q β t:=by
      unfold weakPointwiseSinMoment ν
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun φ=>by
        change angularWeight t*weakUnweightedA u (t,φ)*graphAngular g t φ=
          -(q:ℝ)*angularWeight t*v t*(weakUnweightedA u (t,φ)*sin ((q:ℝ)*φ+β))
        rw [single_phase_graph_actual_angle q β v t φ]
        ring
    rw [J,X,←T]
    ring
  rw [X,Y]
  have I:=physical_mode_radial_energy_integrable G
  -- Both nonnegative terms of the real physical modal energy are integrable.
  have I0:Integrable (modeWeakPair q v v) μ:=(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp I
  have R0:Integrable (fun t=>radialWeight t*(deriv v t)^2) μ:=by
    have C:ContinuousOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1):=by
      intro t T
      exact ((jacobi_radial_weight_d T).continuousAt.mul ((G.equation.jets t T).2.continuousAt.pow 2)).continuousWithinAt
    apply I0.mono' (C.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have RP:0≤radialWeight t:=(div_pos (AnnularRT.ang_pos T) (sq_pos_of_pos T.1)).le
    have AP:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (AnnularRT.ang_pos T))).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg RP (sq_nonneg _))]
    unfold modeWeakPair
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (q:ℝ)) AP) (sq_nonneg (v t))]
  have A0:Integrable (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) μ:=by
    have C:ContinuousOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1):=by
      intro t T
      exact ((continuousAt_const.mul (jacobi_angular_weight_d T).continuousAt).mul
        ((G.equation.jets t T).1.continuousAt.pow 2)).continuousWithinAt
    apply I0.mono' (C.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have RP:0≤radialWeight t:=(div_pos (AnnularRT.ang_pos T) (sq_pos_of_pos T.1)).le
    have AP:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (AnnularRT.ang_pos T))).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) AP) (sq_nonneg _))]
    unfold modeWeakPair
    nlinarith only [mul_nonneg RP (sq_nonneg (deriv v t))]
  rw [←integral_add R0 A0]
  unfold actualModeEnergy
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  exact ae_of_all _ fun t=>by unfold modeWeakPair;ring

#print axioms actual_weak_single_phase_pairing
end AdS4CFT3.DiskQES.Angular
