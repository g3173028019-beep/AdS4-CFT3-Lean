import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentPolarDiffusion
/-!
# Locally uniform actual polar diffusion scaling away from the special ray

The joint momentum-frequency result is stronger than a
pointwise fixed-ray limit. Test it on the product filter
of momentum collapse and a neighborhood of a velocity
ratio. This directly gives locally uniform convergence
of the actual scaled hot polar response to its diffusive
propagator on the closed causal half-plane excluding B.
The compact-circle consequence is used to remove that
single apparent special point by holomorphy.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology Uniformity
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HotShearHydro

def incoherentOffSpecial (a:ℝ):Set ℂ:=closedRight∩({(specialScale a:ℂ)}ᶜ:Set ℂ)
def scaledIncoherentPolar (a K:ℝ) (ha:0≤a) (hot:a<3) (K0:0<K) (ell:ℂ):ℂ:=
  (K:ℂ)*trueHotPolarMinusTrace a K ha hot K0 (ell*(K:ℂ))
def limitingIncoherentPolar (a:ℝ) (ell:ℂ):ℂ:=
  -(opticalIncoherentResidue a)/(ell+(incoherentD a:ℂ))

lemma limiting_incoherent_continuousAt {a:ℝ} (ha:0<a) (hot:a<3)
    {ell:ℂ} (Lc:ell∈closedRight):
    ContinuousAt (limitingIncoherentPolar a) ell:=by
  have P:ContinuousAt (fun _:ℂ=> -(opticalIncoherentResidue a)) ell:=continuousAt_const
  have Q:ContinuousAt (fun x:ℂ=>x+(incoherentD a:ℂ)) ell:=
    continuousAt_id.add continuousAt_const
  have D:ell+(incoherentD a:ℂ)≠0:=incoherent_den_nonzero ha hot Lc
  exact P.div Q D

theorem actual_hot_incoherent_locally_uniform {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a:ℝ} (ha:0<a) (hot:a<3) {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)):
    TendstoLocallyUniformlyOn (fun i=>scaledIncoherentPolar a (K i) ha.le hot (Kpos i))
      (limitingIncoherentPolar a) l (incoherentOffSpecial a):=by
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro ell E
  let L:=l ×ˢ 𝓝[incoherentOffSpecial a] ell
  let k:=fun z:ι × ℂ=>K z.1
  let s:=fun z:ι × ℂ=>z.2*(k z:ℂ)
  have kpos:∀z,0<k z:=fun z=>Kpos z.1
  have kL:Tendsto k L (𝓝 0):=KL.comp tendsto_fst
  have kC:Tendsto (fun z:ι × ℂ=>(k z:ℂ)) L (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp kL
  have qL:Tendsto (fun z:ι × ℂ=>z.2) L (𝓝 ell):=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have SL:Tendsto s L (𝓝 0):=by simpa only [s,mul_zero] using qL.mul kC
  have Q:∀ᶠ z:ι × ℂ in L,z.2∈incoherentOffSpecial a:=
    tendsto_snd.eventually self_mem_nhdsWithin
  have S:∀ᶠ z in L,s z∈closedRight:=by
    filter_upwards [Q] with z H
    change 0≤(z.2*(k z:ℂ)).re
    simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonneg H.1 (kpos z).le
  have R:Tendsto (fun z=>s z/(k z:ℂ)) L (𝓝 ell):=by
    apply qL.congr'
    exact Eventually.of_forall (fun z=>by
      change z.2=z.2*(k z:ℂ)/(k z:ℂ)
      exact (mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (kpos z).ne')).symm)
  have T:=actual_hot_incoherent_polar_diffusion ha hot kpos kL SL S R E.1 (by simpa using E.2)
  have U:Tendsto (fun z:ι × ℂ=>scaledIncoherentPolar a (K z.1) ha.le hot (Kpos z.1) z.2) L
      (𝓝 (limitingIncoherentPolar a ell)):=T
  have V:Tendsto (fun z:ι × ℂ=>limitingIncoherentPolar a z.2) L
      (𝓝 (limitingIncoherentPolar a ell)):=
    (limiting_incoherent_continuousAt ha hot E.1).tendsto.comp qL
  exact (V.prodMk_nhds U).mono_right (nhds_le_uniformity _)

theorem actual_hot_incoherent_uniform_compact {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a:ℝ} (ha:0<a) (hot:a<3) {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0))
    {C:Set ℂ} (CC:IsCompact C) (C0:C⊆incoherentOffSpecial a):
    TendstoUniformlyOn (fun i=>scaledIncoherentPolar a (K i) ha.le hot (Kpos i))
      (limitingIncoherentPolar a) l C:=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact CC).mp
    ((actual_hot_incoherent_locally_uniform ha hot Kpos KL).mono C0)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
