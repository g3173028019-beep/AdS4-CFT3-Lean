import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusShearScale
import Mathlib.Analysis.Complex.LocallyUniformLimit
/-!
# Uniform continued physical source on bounded frequency-ratio disks
The small real positive momentum limit is taken on disks
of complex ratios, including Re ell < 0. Actual global
horizon-regular fields exist on a common neighborhood for
each such disk, and the scaled UV source converges locally
uniformly to the shear affine dispersion function.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter Metric
open scoped Topology Uniformity
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro

def shearScaledU (a:ℝ) (ha:0≤a) (hot:a<3) (K:ℝ) (ell:ℂ):ℂ:=
  shearContinuedU a K ha hot (ell*(K:ℂ))/(K:ℂ)

lemma shear_physical_disk_eventual {a:ℝ} (ha:0≤a) (hot:a<3)
    {A:Set FrobParameter} (AN:A∈𝓝 (shearBase a)) (c:ℂ) (r:ℝ):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∀ell∈closedBall c r,shearPhysicalP a K (ell*(K:ℂ))∈A:=by
  obtain ⟨δ,δ0,D⟩:=Metric.mem_nhds_iff.mp AN
  have KL:Tendsto (fun K:ℝ=>K) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have R:Tendsto (rootP a) (𝓝[>] 0) (𝓝 (c0 a)):=by
    simpa only [rootP_zero ha] using ((rootP_cont a).tendsto 0).mono_left nhdsWithin_le_nhds
  let M:=‖c‖+|r|+1
  have M0:0<M:=by dsimp [M];positivity
  have Z:∀ᶠ K:ℝ in 𝓝[>] 0,dist K 0<min δ (δ/M):=
    KL.eventually (ball_mem_nhds 0 (lt_min δ0 (div_pos δ0 M0)))
  filter_upwards [Z,R.eventually (ball_mem_nhds _ δ0)] with K K0 R0
  intro ell EL
  apply D
  change dist (shearPhysicalP a K (ell*(K:ℂ))) (shearBase a)<δ
  rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
  change dist K 0<δ∧dist (rootP a K) (c0 a)<δ∧dist (ell*(K:ℂ)) 0<δ
  have Kδ:=lt_min_iff.mp K0
  refine ⟨Kδ.1,R0,?_⟩
  have EL':‖ell-c‖≤r:=by simpa only [mem_closedBall,dist_eq_norm] using EL
  have EB:‖ell‖≤M:=by
    dsimp [M]
    have T:=norm_le_norm_add_norm_sub c ell
    rw [norm_sub_rev] at T
    linarith [le_abs_self r]
  rw [dist_zero_right,norm_mul,Complex.norm_real]
  have KK:‖K‖<δ/M:=by simpa only [dist_zero_right] using Kδ.2
  have Q:‖K‖*M<δ:=(lt_div_iff₀ M0).mp KK
  exact (mul_le_mul_of_nonneg_right EB (norm_nonneg _)).trans_lt (by rwa [mul_comm])

theorem actual_shear_scaled_locally_uniform {a:ℝ} (ha:0≤a) (hot:a<3):
    TendstoLocallyUniformlyOn (shearScaledU a ha hot) (fun ell=>ell+(shearD a:ℂ))
      (𝓝[>] (0:ℝ)) univ:=by
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro ell _
  let L:Filter (ℝ × ℂ):=(𝓝[>] 0) ×ˢ 𝓝[univ] ell
  let K:=fun z:ℝ × ℂ=>z.1
  let s:=fun z:ℝ × ℂ=>z.2*(z.1:ℂ)
  have KP:∀ᶠ z:ℝ × ℂ in L,0<K z:=tendsto_fst.eventually self_mem_nhdsWithin
  have KL:Tendsto K L (𝓝 0):=tendsto_fst.mono_right nhdsWithin_le_nhds
  have EL:Tendsto (fun z:ℝ × ℂ=>z.2) L (𝓝 ell):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have KC:Tendsto (fun z:ℝ × ℂ=>(K z:ℂ)) L (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have SL:Tendsto s L (𝓝 0):=by simpa only [s,mul_zero] using EL.mul KC
  have R:Tendsto (fun z=>s z/(K z:ℂ)) L (𝓝 ell):=by
    apply EL.congr'
    filter_upwards [KP] with z h
    dsimp [s,K] at *
    exact (mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr h.ne')).symm
  have U:=actual_continued_shear_source_scaling ha hot KP KL SL R
  have V:Tendsto (fun z:ℝ × ℂ=>z.2+(shearD a:ℂ)) L (𝓝 (ell+(shearD a:ℂ))):=
    EL.add tendsto_const_nhds
  exact (V.prodMk_nhds U).mono_right (nhds_le_uniformity _)

theorem actual_shear_scaled_uniform_compact {a:ℝ} (ha:0≤a) (hot:a<3)
    {C:Set ℂ} (CC:IsCompact C):
    TendstoUniformlyOn (shearScaledU a ha hot) (fun ell=>ell+(shearD a:ℂ)) (𝓝[>] (0:ℝ)) C:=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact CC).mp
    ((actual_shear_scaled_locally_uniform ha hot).mono (subset_univ _))

theorem actual_shear_scaled_analytic_disk {a:ℝ} (ha:0≤a) (hot:a<3) (c:ℂ) (r:ℝ):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∀ell∈closedBall c r,AnalyticAt ℂ (shearScaledU a ha hot K) ell:=by
  filter_upwards [shear_physical_disk_eventual ha hot (shearJointDomain_mem_nhds ha hot) c r] with K H
  intro ell EL
  have A:=shear_joint_frequency_analytic ha hot (H ell EL)
  have B:AnalyticAt ℂ (fun z:ℂ=>z*(K:ℂ)) ell:=analyticAt_id.mul analyticAt_const
  exact (A.comp (f:=fun z:ℂ=>z*(K:ℂ)) B).div_const

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
