import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundQNM
import Mathlib.Analysis.Calculus.Deriv.Slope
/-!
# Actual normalized acoustic Robin pole residue
The true polar Green function is −V/D, with D the
physical Robin source. At its simple zero the exact
residue is −V/D'. The scaled physical determinant has
derivative converging uniformly to one; conversion from
attenuation d to frequency s contributes ε². Combining
this with ε V→c₀ ell gives the exact leading
ε³ times residue → −c₀ ell along a bounded acoustic
attenuation path, on either sound branch.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro

def soundPoleResidue (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  -soundRobinValue a K ha hot s/deriv (soundRobinSource a K ha hot) s

theorem actual_sound_punctured_residue {a K:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (P:shearPhysicalP a K s∈shearJointDomain a ha hot)
    (Z:soundRobinSource a K ha hot s=0)
    (N:deriv (soundRobinSource a K ha hot) s≠0):
    Tendsto (fun z=>(z-s)*soundContinuedPolar a K ha hot z) (𝓝[≠] s)
      (𝓝 (soundPoleResidue a K ha hot s)):=by
  obtain ⟨A,B⟩:=sound_robin_analytic ha hot P
  have T:Tendsto (fun z=>soundRobinSource a K ha hot z/(z-s)) (𝓝[≠] s)
      (𝓝 (deriv (soundRobinSource a K ha hot) s)):=by
    simpa only [slope_fun_def_field,Z,sub_zero] using A.differentiableAt.hasDerivAt.tendsto_slope
  unfold soundPoleResidue
  apply ((B.continuousAt.neg.tendsto.mono_left nhdsWithin_le_nhds).div T N).congr
  intro z
  unfold soundContinuedPolar
  change (-soundRobinValue a K ha hot z)/(soundRobinSource a K ha hot z/(z-s))=_
  rw [div_div_eq_mul_div]
  ring

theorem actual_sound_scaled_derivative_uniform {a:ℝ} (ha:0≤a) (hot:a<3) {ell:ℂ}
    (L:ell^2= -1/2) (c:ℂ) (r:ℝ):
    TendstoUniformlyOn (fun ε=>deriv (scaledSoundSource a ha hot ell ε)) (fun _=>1)
      (𝓝[>] (0:ℝ)) (closedBall c r):=by
  let R:=r+1
  have A:∀ᶠ ε:ℝ in 𝓝[>] 0,DifferentiableOn ℂ (scaledSoundSource a ha hot ell ε) (ball c R):=by
    filter_upwards [actual_sound_scaled_analytic_disk ha hot ell c R] with ε H
    exact fun z Z=>(H z (ball_subset_closedBall Z)).differentiableAt.differentiableWithinAt
  have L0:=(actual_sound_scaled_locally_uniform ha hot L).1
  have T:=(L0.mono (subset_univ (ball c R))).deriv A isOpen_ball
  have U:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall c r)).mp (T.mono (closedBall_subset_ball (lt_add_one r)))
  have E:deriv (fun d:ℂ=>d+(soundAttenuation a:ℂ))=(fun _=>1):=by
    funext z;exact ((hasDerivAt_id z).add_const _).deriv
  rw [E] at U
  exact U

theorem actual_sound_residue_normalization {a:ℝ} (ha:0≤a) (hot:a<3) {ell:ℂ} (L:ell^2= -1/2)
    {d:ℝ→ℂ} {c:ℂ} {r:ℝ} (B:∀ᶠ ε:ℝ in 𝓝[>] 0,d ε∈closedBall c r):
    Tendsto (fun ε:ℝ=>(ε:ℂ)^3*soundPoleResidue a (ε^2) ha hot (soundContinuedFrequency ε ell (d ε)))
      (𝓝[>] (0:ℝ)) (𝓝 (-((c0 a:ℂ)*ell))):=by
  let l:=𝓝[>] (0:ℝ)
  have V:=(actual_sound_scaled_uniform_compact ha hot L (isCompact_closedBall c r)).2
  have VL:Tendsto (fun ε=>scaledSoundValue a ha hot ell ε (d ε)) l (𝓝 ((c0 a:ℂ)*ell)):=by
    apply Metric.tendsto_nhds.mpr
    intro η η0
    rw [Metric.tendstoUniformlyOn_iff] at V
    filter_upwards [V η η0,B] with ε T D
    rw [dist_comm]
    exact T _ D
  have U:=actual_sound_scaled_derivative_uniform ha hot L c r
  have DL:Tendsto (fun ε=>deriv (scaledSoundSource a ha hot ell ε) (d ε)) l (𝓝 1):=by
    apply Metric.tendsto_nhds.mpr
    intro η η0
    rw [Metric.tendstoUniformlyOn_iff] at U
    filter_upwards [U η η0,B] with ε T D
    rw [dist_comm]
    exact T _ D
  have T:=VL.neg.div DL one_ne_zero
  simp only [div_one] at T
  have T':Tendsto (fun ε:ℝ=> -scaledSoundValue a ha hot ell ε (d ε)/
      deriv (scaledSoundSource a ha hot ell ε) (d ε)) l (𝓝 (-((c0 a:ℂ)*ell))):=by
    exact T
  apply T'.congr'
  filter_upwards [B,sound_physical_disk_eventual ha (shearJointDomain_mem_nhds ha hot) ell c r,
    self_mem_nhdsWithin,DL.eventually_ne one_ne_zero] with ε D P E DN
  have en:(ε:ℂ)≠0:=ofReal_ne_zero.mpr (ne_of_gt (show 0<ε from E))
  have H:=sound_scaled_derivative_from_source ha hot (P (d ε) D)
  have sn:deriv (soundRobinSource a (ε^2) ha hot) (soundContinuedFrequency ε ell (d ε))≠0:=by
    intro Z
    rw [H,Z,zero_mul,zero_div] at DN
    exact DN rfl
  change -scaledSoundValue a ha hot ell ε (d ε)/deriv (scaledSoundSource a ha hot ell ε) (d ε)=_
  rw [H]
  unfold scaledSoundValue soundPoleResidue
  field_simp [en,sn] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
