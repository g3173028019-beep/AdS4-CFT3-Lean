import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusShearQNM
import Mathlib.Analysis.Calculus.Deriv.Slope
/-!
# Physical QNM residue and its hydrodynamic normalization
The actual pole residue in frequency s is C(s*)/U'(s*).
The joint trajectory gives C→1 and compact holomorphic
derivative convergence gives U'→1 uniformly on all bounded
ratios. Thus, along the genuine damped shear QNM, the
residue tends to unity in the normalized master channel.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro

def shearPoleResidue (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  shearContinuedC a K ha hot s/deriv (shearContinuedU a K ha hot) s

theorem actual_continued_shear_punctured_residue {a K:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (P:shearPhysicalP a K s∈shearJointDomain a ha hot)
    (U:shearContinuedU a K ha hot s=0)
    (D:deriv (shearContinuedU a K ha hot) s≠0):
    Tendsto (fun z=>(z-s)*shearContinuedGreen a K ha hot z) (𝓝[≠] s)
      (𝓝 (shearPoleResidue a K ha hot s)):=by
  have AU:AnalyticAt ℂ (shearContinuedU a K ha hot) s:=shear_joint_frequency_analytic ha hot P
  have AC:AnalyticAt ℂ (shearContinuedC a K ha hot) s:=shear_joint_canonical_analytic ha hot P
  have L:Tendsto (fun z=>shearContinuedU a K ha hot z/(z-s)) (𝓝[≠] s)
      (𝓝 (deriv (shearContinuedU a K ha hot) s)):=by
    simpa only [slope_fun_def_field,U,sub_zero] using AU.differentiableAt.hasDerivAt.tendsto_slope
  unfold shearPoleResidue
  apply ((AC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div L D).congr
  intro z
  unfold shearContinuedGreen
  change shearContinuedC a K ha hot z/(shearContinuedU a K ha hot z/(z-s))=_
  rw [div_div_eq_mul_div]
  ring

theorem actual_shear_scaled_derivative_uniform {a:ℝ} (ha:0≤a) (hot:a<3) (c:ℂ) (r:ℝ):
    TendstoUniformlyOn (fun K=>deriv (shearScaledU a ha hot K)) (fun _=>1)
      (𝓝[>] (0:ℝ)) (closedBall c r):=by
  let R:=r+1
  have A:∀ᶠ K:ℝ in 𝓝[>] 0,DifferentiableOn ℂ (shearScaledU a ha hot K) (ball c R):=by
    filter_upwards [actual_shear_scaled_analytic_disk ha hot c R] with K H
    exact fun z Z=>(H z (ball_subset_closedBall Z)).differentiableAt.differentiableWithinAt
  have L:=((actual_shear_scaled_locally_uniform ha hot).mono (subset_univ (ball c R))).deriv A isOpen_ball
  have U:= (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall c r)).mp (L.mono (closedBall_subset_ball (lt_add_one r)))
  have E:deriv (fun ell:ℂ=>ell+(shearD a:ℂ))=(fun _=>1):=by
    funext z;exact ((hasDerivAt_id z).add_const _).deriv
  rw [E] at U
  exact U

theorem actual_shear_residue_limit_on_contour {a:ℝ} (ha:0≤a) (hot:a<3)
    {ell:ℝ→ℂ} {c:ℂ} {r:ℝ} (B:∀ᶠ K:ℝ in 𝓝[>] 0,ell K∈closedBall c r):
    Tendsto (fun K=>shearPoleResidue a K ha hot (ell K*(K:ℂ))) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  let l:=𝓝[>] (0:ℝ)
  let p:=fun K:ℝ=>shearPhysicalP a K (ell K*(K:ℂ))
  have P:Tendsto p l (𝓝 (shearBase a)):=by
    intro A H
    change ∀ᶠ K in l,p K∈A
    filter_upwards [B,shear_physical_disk_eventual ha hot H c r] with K E HA
    exact HA (ell K) E
  have C0:=shear_joint_canonical_continuousAt ha hot
  have C:Tendsto (fun K=>shearContinuedC a K ha hot (ell K*(K:ℂ))) l (𝓝 1):=by
    have T:=C0.tendsto.comp P
    simpa only [Function.comp_def,p,shearContinuedC,shear_joint_base_canonical ha hot] using T
  have U:=actual_shear_scaled_derivative_uniform ha hot c r
  have D:Tendsto (fun K=>deriv (shearScaledU a ha hot K) (ell K)) l (𝓝 1):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    rw [Metric.tendstoUniformlyOn_iff] at U
    filter_upwards [U ε ep,B] with K E BK
    rw [dist_comm]
    exact E _ BK
  have DD:Tendsto (fun K=>deriv (shearContinuedU a K ha hot) (ell K*(K:ℂ))) l (𝓝 1):=by
    apply D.congr'
    filter_upwards [self_mem_nhdsWithin,P.eventually (shearJointDomain_mem_nhds ha hot)] with K Kp KP
    exact shear_scaled_derivative_eq ha hot Kp KP
  change Tendsto ((fun K=>shearContinuedC a K ha hot (ell K*(K:ℂ)))/
    (fun K=>deriv (shearContinuedU a K ha hot) (ell K*(K:ℂ)))) l (𝓝 (1:ℂ))
  simpa only [div_one] using C.div DD one_ne_zero

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
