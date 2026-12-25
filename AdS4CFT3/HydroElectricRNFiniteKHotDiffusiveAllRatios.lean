import AdS4CFT3.HydroElectricRNFiniteKHotDiffusivePhysical
import AdS4CFT3.HydroElectricRNFiniteKHotUltraslowPlus
import AdS4CFT3.HydroElectricRNHotIsothermalSusceptibility
/-!
# Complete genuine longitudinal hydrodynamic diffusion-scale matrix
The positive root is now uniformly controlled also at ell=0,
even on paths with s/K² diverging, by the actual charged
polynomial Wronskian and causal coercivity. The negative
root is already uniform at its apparent algebraic special
ray. Therefore every finite causal ell=s/K has the true
full four-density and electric admittance limits, including
the exact static and ultraslow boundary.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotDarboux HomogeneousStatic Polar HotPhotonHydro

theorem actual_hot_positive_diffusive_all_ratios {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) (R:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell))
    (Lc:ell∈closedRight):
    Tendsto (fun i=>(K i:ℂ)^2*trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) (s i))
      l (𝓝 (-2*(c0 a:ℂ))) :=by
  by_cases E:ell=0
  · rw [E] at R
    exact actual_hot_positive_ultraslow_background ha hot Kpos KL SL S R
  · exact actual_hot_positive_diffusive_background ha hot Kpos KL SL S R Lc E

theorem actual_hot_full_diffusive_matrix_all_ratios {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a ν:ℝ} (ha:0<a) (hot:a<3) (ν0:ν≠0) {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) (R:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell))
    (Lc:ell∈closedRight):
    let B:=fun i=>densityCurve ha.le hot (Kpos i) ν (s i)
    Tendsto (fun i=>(K i:ℂ)*(B i).energyMetric) l (𝓝 (-(c0 a:ℂ)/3))∧
    Tendsto (fun i=>(K i:ℂ)*(B i).energyElectric) l (𝓝 (-8*(ν:ℂ)/3))∧
    Tendsto (fun i=>(K i:ℂ)*((B i).densityMetric-(a:ℂ)/(2*(ν:ℂ)*(K i:ℂ))))
      l (𝓝 (-(a:ℂ)/(ν:ℂ)))∧
    Tendsto (fun i=>(K i:ℂ)*(B i).densityElectric) l
      (𝓝 (limitingIncoherentPolar a ell-2*(gamma a:ℂ))):=by
  let X:=fun i=>trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) (s i)
  let Y:=fun i=>trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (s i)
  have Rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    have H:Tendsto (fun i=>rootP a (K i)) l (𝓝 (rootP a 0)):=((rootP_cont a).tendsto 0).comp KL
    rw [rootP_zero ha.le] at H
    exact (Complex.continuous_ofReal.tendsto _).comp H
  have Rm:Tendsto (fun i=>(rootM a (K i):ℂ)) l (𝓝 0):=by
    have H:Tendsto (fun i=>rootM a (K i)) l (𝓝 (rootM a 0)):=((rootM_cont a).tendsto 0).comp KL
    rw [rootM_zero ha.le] at H
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp H
  have Δ:Tendsto (fun i=>(delta a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [delta,ofReal_sub,sub_zero] using Rp.sub Rm
  have A:Tendsto (fun i=>(K i:ℂ)^2*X i) l (𝓝 (-2*(c0 a:ℂ))):=
    actual_hot_positive_diffusive_all_ratios ha hot Kpos KL SL S R Lc
  have B:Tendsto (fun i=>(K i:ℂ)*Y i) l (𝓝 (limitingIncoherentPolar a ell)):=
    actual_hot_incoherent_diffusion_all_ratios ha hot Kpos KL SL S R Lc
  exact diffusive_readout_limits ha ν0 (Eventually.of_forall Kpos) KL Rp Rm Δ A B

theorem actual_hot_full_longitudinal_diffusive_all_ratios {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a ν:ℝ} (ha:0<a) (hot:a<3) (ν0:ν≠0) {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) (R:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell))
    (Lc:ell∈closedRight):
    let B:=fun i=>densityCurve ha.le hot (Kpos i) ν (s i)
    Tendsto (fun i=> -s i*(B i).densityElectric) l
      (𝓝 (ell*(2*(gamma a:ℂ)+opticalIncoherentResidue a/(ell+(incoherentD a:ℂ))))) :=by
  let B:=fun i=>densityCurve ha.le hot (Kpos i) ν (s i)
  have Q:Tendsto (fun i=>(K i:ℂ)*(B i).densityElectric) l
      (𝓝 (limitingIncoherentPolar a ell-2*(gamma a:ℂ))):=
    (actual_hot_full_diffusive_matrix_all_ratios ha hot ν0 Kpos KL SL S R Lc).2.2.2
  have T:=(R.mul Q).neg
  have E:-(ell*(limitingIncoherentPolar a ell-2*(gamma a:ℂ)))=
      ell*(2*(gamma a:ℂ)+opticalIncoherentResidue a/(ell+(incoherentD a:ℂ))):=by
    unfold limitingIncoherentPolar
    rw [sub_eq_add_neg,neg_div]
    ring
  rw [E] at T
  apply T.congr'
  exact Eventually.of_forall (fun i=>by
    have k:(K i:ℂ)≠0:=ofReal_ne_zero.mpr (Kpos i).ne'
    change -(s i/(K i:ℂ)*((K i:ℂ)*(B i).densityElectric))= -s i*(B i).densityElectric
    field_simp [k] <;>ring)


end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
