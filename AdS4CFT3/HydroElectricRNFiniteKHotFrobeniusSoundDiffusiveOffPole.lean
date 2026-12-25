import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundPartner
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusShearUniform
/-!
# Positive polar sound branch is pole-free on nonzero diffusive ratio disks
For s=K ell the genuinely continued positive-master Robin
source divided by K² tends to −ell/2. The constant static
terms cancel exactly between axial source/canonical values.
A compact disk strictly away from ell=0 therefore contains
no competing positive-root polar zero for small positive K.
This separates the actual incoherent diffusive mode from
the acoustic positive branch.
-/
noncomputable section
set_option maxHeartbeats 185000
open Real Complex Set Filter Metric
open scoped Topology Uniformity
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotDarboux HotShearHydro Polar

def soundDiffusiveScaledSource (a:ℝ) (ha:0≤a) (hot:a<3) (K:ℝ) (ell:ℂ):ℂ:=
  soundRobinSource a K ha hot (ell*(K:ℂ))/(K:ℂ)^2

lemma sound_diffusive_source_exact {a K:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (ell:ℂ):
    soundDiffusiveScaledSource a ha hot K ell=
    shearContinuedC a K ha hot (ell*(K:ℂ))/(2*(rootP a K:ℂ))-
      (1/2+ell^2*(K:ℂ))*shearScaledU a ha hot K ell:=by
  have kn:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0.ne'
  have cn:(rootP a K:ℂ)≠0:=ofReal_ne_zero.mpr
    ((lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha K0.le).2.1).ne')
  unfold soundDiffusiveScaledSource soundRobinSource shearScaledU b
  push_cast
  field_simp [kn,cn]

theorem actual_sound_diffusive_scaled_limit {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0≤a) (hot:a<3) {K:ι→ℝ} (KP:∀ᶠ i in l,0<K i) (KL:Tendsto K l (𝓝 0))
    {ell:ι→ℂ} {L:ℂ} (EL:Tendsto ell l (𝓝 L)):
    Tendsto (fun i=>soundDiffusiveScaledSource a ha hot (K i) (ell i)) l (𝓝 (-L/2)):=by
  let s:=fun i=>ell i*(K i:ℂ)
  have KC:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have SL:Tendsto s l (𝓝 0):=by simpa only [s,mul_zero] using EL.mul KC
  have R:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 L):=by
    apply EL.congr'
    filter_upwards [KP] with i I
    exact (mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr I.ne')).symm
  have U:=actual_continued_shear_source_scaling ha hot KP KL SL R
  have P:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [Function.comp_def,rootP_zero ha] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have cn:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have C:Tendsto (fun i=>shearContinuedC a (K i) ha hot (s i)) l (𝓝 1):=by
    have T:=(shear_joint_canonical_continuousAt ha hot).tendsto.comp (shear_physical_p_tendsto ha KL SL)
    simpa only [Function.comp_def,shearContinuedC,shear_joint_base_canonical ha hot] using T
  have B:Tendsto (fun i=>1/2+ell i^2*(K i:ℂ)) l (𝓝 (1/2:ℂ)):=by
    simpa only [mul_zero,add_zero] using ((EL.pow 2).mul KC).const_add (1/2:ℂ)
  have T:= (C.div (P.const_mul (2:ℂ)) (mul_ne_zero two_ne_zero cn)).sub (B.mul U)
  have H:1/(2*(c0 a:ℂ))-(1/2:ℂ)*(L+(shearD a:ℂ))= -L/2:=by
    unfold shearD
    push_cast
    field_simp [cn]
    ring
  rw [H] at T
  apply T.congr'
  filter_upwards [KP] with i I
  exact (sound_diffusive_source_exact ha hot I (ell i)).symm

theorem sound_diffusive_scaled_uniform_compact {a:ℝ} (ha:0≤a) (hot:a<3)
    {C:Set ℂ} (CC:IsCompact C):
    TendstoUniformlyOn (soundDiffusiveScaledSource a ha hot) (fun ell=>-ell/2)
      (𝓝[>] (0:ℝ)) C:=by
  have U:TendstoLocallyUniformlyOn (soundDiffusiveScaledSource a ha hot) (fun ell=>-ell/2)
      (𝓝[>] (0:ℝ)) univ:=by
    apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro ell _
    let l:Filter (ℝ × ℂ):=(𝓝[>] 0) ×ˢ 𝓝[univ] ell
    have KP:∀ᶠ z:ℝ × ℂ in l,0<z.1:=tendsto_fst.eventually self_mem_nhdsWithin
    have KL:Tendsto (fun z:ℝ × ℂ=>z.1) l (𝓝 0):=tendsto_fst.mono_right nhdsWithin_le_nhds
    have EL:Tendsto (fun z:ℝ × ℂ=>z.2) l (𝓝 ell):=tendsto_snd.mono_right nhdsWithin_le_nhds
    have A:=actual_sound_diffusive_scaled_limit ha hot KP KL EL
    have B:Tendsto (fun z:ℝ × ℂ=>-z.2/2) l (𝓝 (-ell/2)):=
      EL.neg.div_const _
    exact (B.prodMk_nhds A).mono_right (nhds_le_uniformity _)
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact CC).mp (U.mono (subset_univ _))

theorem actual_sound_off_diffusive_disk {a:ℝ} (ha:0≤a) (hot:a<3) {c r:ℝ}
    (c0:0<c) (rh:r<c):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∀ell∈closedBall (-(c:ℂ)) r,
      soundRobinSource a K ha hot (ell*(K:ℂ))≠0:=by
  have L:=sound_diffusive_scaled_uniform_compact ha hot (isCompact_closedBall (-(c:ℂ)) r)
  have δ:0<(c-r)/2:=by linarith
  rw [Metric.tendstoUniformlyOn_iff] at L
  filter_upwards [L ((c-r)/2) δ] with K H
  intro ell E Z
  have P:‖ell+(c:ℂ)‖≤r:=by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using E
  have B:=Complex.re_le_norm (ell+(c:ℂ))
  simp only [add_re,ofReal_re] at B
  have T:=H ell E
  unfold soundDiffusiveScaledSource at T
  rw [Z,zero_div,dist_zero_right] at T
  have J:=Complex.re_le_norm (-ell/2)
  have JR:(-ell/2).re= -ell.re/2:=by norm_num [Complex.div_re]
  rw [JR] at J
  linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
