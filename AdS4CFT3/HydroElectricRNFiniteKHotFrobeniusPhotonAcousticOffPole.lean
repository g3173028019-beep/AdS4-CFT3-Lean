import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhotonAcousticExact
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhotonGeneralScale
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundQNM
/-!
# Negative polar branch is regular on the true acoustic scale
At K=ε² and s=ε(ℓ+εd), ℓ²=−1/2, the leading
static terms b₋ G−K/2 cancel, leaving −s². Consequently
the negatively rooted actual Robin source divided by K
tends to −ℓ²=1/2 uniformly on the acoustic attenuation
disk, so no coincident negative polar zero can cancel the
actual positive-root sound pole.
-/
noncomputable section
set_option maxHeartbeats 175000
open Real Complex Set Filter Metric
open scoped Topology Uniformity
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotPhotonHydro HomogeneousStatic HotDarboux Polar

theorem actual_photon_acoustic_source_limit {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {ε:ι→ℝ} (EP:∀ᶠ i in l,0<ε i) (EL:Tendsto ε l (𝓝 0))
    {ell:ℂ} (L:ell^2= -1/2) {d:ι→ℂ} {d0:ℂ} (DL:Tendsto d l (𝓝 d0)):
    Tendsto (fun i=>photonAcousticSource a ha.le hot ell (ε i) (d i)) l (𝓝 (1/2:ℂ)):=by
  let K:=fun i=>(ε i)^2
  let s:=fun i=>soundContinuedFrequency (ε i) ell (d i)
  let p:=fun i=>(rootP a (K i):ℂ)
  have EC:Tendsto (fun i=>(ε i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp EL
  have KL:Tendsto K l (𝓝 0):=by simpa only [K,zero_pow (by norm_num:2≠0)] using EL.pow 2
  have KP:∀ᶠ i in l,0<K i:=by filter_upwards [EP] with i I;exact sq_pos_of_pos I
  have A:Tendsto (fun i=>ell+d i*(ε i:ℂ)) l (𝓝 ell):=by
    simpa only [mul_zero,add_zero] using (DL.mul EC).const_add ell
  have SL:Tendsto s l (𝓝 0):=by
    simpa only [s,soundContinuedFrequency,mul_zero,zero_mul] using EC.mul A
  have SR:Tendsto (fun i=>s i/(ε i:ℂ)) l (𝓝 ell):=by
    apply A.congr'
    filter_upwards [EP] with i I
    unfold s soundContinuedFrequency
    field_simp [ofReal_ne_zero.mpr I.ne']
  have KR:Tendsto (fun i=>(K i:ℂ)/(ε i:ℂ)) l (𝓝 0):=by
    apply EC.congr'
    filter_upwards [EP] with i I
    unfold K
    push_cast
    field_simp [ofReal_ne_zero.mpr I.ne']
  let g:=fun i=>photonContinuedG a (K i) ha.le hot (s i)
  have J:Tendsto (fun i=>(g i+(gamma a:ℂ))/(ε i:ℂ)) l (𝓝 (-(opticalIncoherentResidue a)*ell)):=by
    have H:=actual_photon_arbitrary_scale_jet ha hot KL SL KP EP SR KR
    simpa only [g,photonContinuedG,zero_mul,sub_zero] using H
  have T0:=J.mul EC
  simp only [mul_zero] at T0
  have U:Tendsto (fun i=>g i+(gamma a:ℂ)) l (𝓝 0):=by
    apply T0.congr'
    filter_upwards [EP] with i E
    exact div_mul_cancel₀ _ (ofReal_ne_zero.mpr E.ne')
  have G:Tendsto g l (𝓝 (-(gamma a:ℂ))):=by
    simpa only [add_sub_cancel_right,zero_sub] using U.sub_const (gamma a:ℂ)
  have P:Tendsto p l (𝓝 (c0 a:ℂ)):=by
    simpa only [p,Function.comp_def,rootP_zero ha.le] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have T:=(((P.div_const (8*(a:ℂ))).neg.mul G).sub_const (1/2:ℂ)).sub (A.pow 2)
  have E: -((c0 a:ℂ)/(8*(a:ℂ)))*(-(gamma a:ℂ))-1/2-ell^2=1/2:=by
    rw [L]
    have H:(specialScale a:ℂ)*(gamma a:ℂ)=1/2:=special_gamma_half ha
    unfold specialScale at H
    push_cast at H
    linear_combination (norm:=ring) H
  rw [E] at T
  apply T.congr'
  filter_upwards [EP] with i I
  exact (acoustic_negative_source_exact ha hot I ell (d i)).symm

theorem photon_acoustic_source_uniform_compact {a:ℝ} (ha:0<a) (hot:a<3)
    {ell:ℂ} (L:ell^2= -1/2) {C:Set ℂ} (CC:IsCompact C):
    TendstoUniformlyOn (photonAcousticSource a ha.le hot ell) (fun _=>1/2)
      (𝓝[>] (0:ℝ)) C:=by
  have U:TendstoLocallyUniformlyOn (photonAcousticSource a ha.le hot ell) (fun _=>1/2)
      (𝓝[>] (0:ℝ)) univ:=by
    apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro d _
    let l:Filter (ℝ × ℂ):=(𝓝[>] 0) ×ˢ 𝓝[univ] d
    have EP:∀ᶠ z:ℝ × ℂ in l,0<z.1:=tendsto_fst.eventually self_mem_nhdsWithin
    have EL:Tendsto (fun z:ℝ × ℂ=>z.1) l (𝓝 0):=tendsto_fst.mono_right nhdsWithin_le_nhds
    have DL:Tendsto (fun z:ℝ × ℂ=>z.2) l (𝓝 d):=tendsto_snd.mono_right nhdsWithin_le_nhds
    have A:=actual_photon_acoustic_source_limit ha hot EP EL L DL
    have B:Tendsto (fun _:ℝ × ℂ=>(1/2:ℂ)) l (𝓝 (1/2:ℂ)):=tendsto_const_nhds
    exact (B.prodMk_nhds A).mono_right (nhds_le_uniformity _)
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact CC).mp (U.mono (subset_univ _))

theorem actual_incoherent_off_sound_disk {a:ℝ} (ha:0<a) (hot:a<3)
    {ell:ℂ} (L:ell^2= -1/2) (c:ℂ) (r:ℝ):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∀d∈closedBall c r,
      incoherentRobinSource a (ε^2) ha.le hot (soundContinuedFrequency ε ell d)≠0:=by
  have U:=photon_acoustic_source_uniform_compact ha hot L (isCompact_closedBall c r)
  rw [Metric.tendstoUniformlyOn_iff] at U
  filter_upwards [U (1/4) (by norm_num)] with ε T
  intro d D Z
  have H:=T d D
  unfold photonAcousticSource at H
  rw [Z,zero_div,dist_zero_right] at H
  norm_num [div_eq_mul_inv,norm_mul] at H

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
