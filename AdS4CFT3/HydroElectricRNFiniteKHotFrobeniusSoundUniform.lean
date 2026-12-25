import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundDeterminant
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundDomain
/-!
# Compact uniform actual acoustic determinant and noncancellation
Joint attenuation convergence implies locally uniform
determinant and numerator convergence on the whole complex
attenuation plane, on any bounded disk for sufficiently
small momentum. The actual frequency solution is analytic
through the damped side at every point of those disks.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set Filter Metric
open scoped Topology Uniformity
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro

theorem actual_sound_scaled_locally_uniform {a:ℝ} (ha:0≤a) (hot:a<3) {ell:ℂ} (L:ell^2= -1/2):
    TendstoLocallyUniformlyOn (scaledSoundSource a ha hot ell) (fun d=>d+(soundAttenuation a:ℂ))
      (𝓝[>] (0:ℝ)) univ∧
    TendstoLocallyUniformlyOn (scaledSoundValue a ha hot ell) (fun _=>(c0 a:ℂ)*ell)
      (𝓝[>] (0:ℝ)) univ:=by
  constructor
  · apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro d _
    let Lf:Filter (ℝ × ℂ):=𝓝[>] 0 ×ˢ 𝓝[univ] d
    have EP:∀ᶠ z:ℝ × ℂ in Lf,0<z.1:=tendsto_fst.eventually self_mem_nhdsWithin
    have EL:Tendsto (fun z:ℝ × ℂ=>z.1) Lf (𝓝 0):=tendsto_fst.mono_right nhdsWithin_le_nhds
    have DL:Tendsto (fun z:ℝ × ℂ=>z.2) Lf (𝓝 d):=tendsto_snd.mono_right nhdsWithin_le_nhds
    have U:=(actual_continued_sound_determinant_limit ha hot EP EL L DL).1
    have V:Tendsto (fun z:ℝ × ℂ=>z.2+(soundAttenuation a:ℂ)) Lf (𝓝 (d+(soundAttenuation a:ℂ))):=
      DL.add tendsto_const_nhds
    exact (V.prodMk_nhds U).mono_right (nhds_le_uniformity _)
  · apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro d _
    let Lf:Filter (ℝ × ℂ):=𝓝[>] 0 ×ˢ 𝓝[univ] d
    have EP:∀ᶠ z:ℝ × ℂ in Lf,0<z.1:=tendsto_fst.eventually self_mem_nhdsWithin
    have EL:Tendsto (fun z:ℝ × ℂ=>z.1) Lf (𝓝 0):=tendsto_fst.mono_right nhdsWithin_le_nhds
    have DL:Tendsto (fun z:ℝ × ℂ=>z.2) Lf (𝓝 d):=tendsto_snd.mono_right nhdsWithin_le_nhds
    have U:=(actual_continued_sound_determinant_limit ha hot EP EL L DL).2
    exact (tendsto_const_nhds.prodMk_nhds U).mono_right (nhds_le_uniformity _)

theorem actual_sound_scaled_uniform_compact {a:ℝ} (ha:0≤a) (hot:a<3) {ell:ℂ} (L:ell^2= -1/2)
    {A:Set ℂ} (C:IsCompact A):
    TendstoUniformlyOn (scaledSoundSource a ha hot ell) (fun d=>d+(soundAttenuation a:ℂ))
      (𝓝[>] (0:ℝ)) A∧
    TendstoUniformlyOn (scaledSoundValue a ha hot ell) (fun _=>(c0 a:ℂ)*ell)
      (𝓝[>] (0:ℝ)) A:=by
  obtain ⟨U,N⟩:=actual_sound_scaled_locally_uniform ha hot L
  exact ⟨(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact C).mp (U.mono (subset_univ _)),
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact C).mp (N.mono (subset_univ _))⟩

theorem actual_sound_scaled_analytic_disk {a:ℝ} (ha:0≤a) (hot:a<3) (ell c:ℂ) (r:ℝ):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∀d∈closedBall c r,AnalyticAt ℂ (scaledSoundSource a ha hot ell ε) d:=by
  filter_upwards [sound_physical_disk_eventual ha (shearJointDomain_mem_nhds ha hot) ell c r] with ε P
  intro d D
  have A:AnalyticAt ℂ (soundRobinSource a (ε^2) ha hot) (soundContinuedFrequency ε ell d):=
    (sound_robin_analytic ha hot (P d D)).1
  have B:AnalyticAt ℂ (soundContinuedFrequency ε ell) d:=by
    unfold soundContinuedFrequency
    fun_prop
  exact (A.comp (f:=soundContinuedFrequency ε ell) B).div_const

theorem actual_sound_value_nonzero_disk {a:ℝ} (ha:0≤a) (hot:a<3) {ell:ℂ} (L:ell^2= -1/2)
    (c:ℂ) (r:ℝ):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∀d∈closedBall c r,soundRobinValue a (ε^2) ha hot (soundContinuedFrequency ε ell d)≠0:=by
  have N:((c0 a:ℂ)*ell)≠0:=mul_ne_zero (ofReal_ne_zero.mpr (by unfold c0;linarith)) (acoustic_ell_ne L)
  have U:=(actual_sound_scaled_uniform_compact ha hot L (isCompact_closedBall c r)).2
  rw [Metric.tendstoUniformlyOn_iff] at U
  filter_upwards [U (‖(c0 a:ℂ)*ell‖/2) (div_pos (norm_pos_iff.mpr N) (by norm_num))] with ε E
  intro d D H
  have E0:=E d D
  unfold scaledSoundValue at E0
  rw [H,mul_zero,dist_zero_right] at E0
  linarith [norm_pos_iff.mpr N]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
