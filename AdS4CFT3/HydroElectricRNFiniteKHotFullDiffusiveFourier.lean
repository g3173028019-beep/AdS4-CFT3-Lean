import AdS4CFT3.HydroElectricRNFiniteKHotFullDiffusiveFourierCore
import AdS4CFT3.HydroElectricRNFiniteKHotDiffusiveAllRatios
/-!
# True RN longitudinal electric transport on every diffusion-scale Fourier ray
The actual physical metric-fixed longitudinal admittance
L=−s R_zz is evaluated at real frequency ω=rK.
Its dissipative part approaches η r²/(D_inc²+r²) and
its reactive part approaches −2γr−η D_inc r/(D_inc²+r²).
This includes r=0 by the uniform ultraslow theorem and
uses the actual radial source and branch limits.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HomogeneousStatic HotShearHydro Polar

theorem actual_hot_full_diffusive_Fourier_ray {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a ν:ℝ} (ha:0<a) (hot:a<3) (ν0:ν≠0) {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0))
    (r:ℝ):
    let s:=fun i=>realAxis (r*K i)
    let B:=fun i=>densityCurve ha.le hot (Kpos i) ν (s i)
    Tendsto (fun i=> -s i*(B i).densityElectric) l (𝓝 (fullDiffusiveAdmittance a (realAxis r))):=by
  let s:=fun i=>realAxis (r*K i)
  have E:∀i,s i=realAxis r*(K i:ℂ):=by intro i;unfold s realAxis;push_cast;ring
  have KC:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have SL:Tendsto s l (𝓝 0):=by
    have T:=KC.const_mul (realAxis r)
    simp only [mul_zero] at T
    exact T.congr' (Eventually.of_forall (fun i=>(E i).symm))
  have R:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 (realAxis r)):=
    tendsto_const_nhds.congr' (Eventually.of_forall (fun i=>by
      change realAxis r=s i/(K i:ℂ)
      rw [E,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (Kpos i).ne')]))
  have S:∀ᶠ i in l,s i∈closedRight:=Eventually.of_forall (fun i=>realAxis_mem (r*K i))
  exact actual_hot_full_longitudinal_diffusive_all_ratios ha hot ν0 Kpos KL SL S R (realAxis_mem r)

theorem actual_hot_full_diffusive_Fourier_parts {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a ν:ℝ} (ha:0<a) (hot:a<3) (ν0:ν≠0) {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0))
    (r:ℝ):
    let s:=fun i=>realAxis (r*K i)
    let B:=fun i=>densityCurve ha.le hot (Kpos i) ν (s i)
    let L:=fun i=> -s i*(B i).densityElectric
    Tendsto (fun i=>(L i).re) l (𝓝 ((1-gamma a)^2*r^2/(incoherentD a^2+r^2)))∧
    Tendsto (fun i=>(L i).im) l
      (𝓝 (-2*gamma a*r-(1-gamma a)^2*incoherentD a*r/(incoherentD a^2+r^2))):=by
  have T:=actual_hot_full_diffusive_Fourier_ray ha hot ν0 Kpos KL r
  have A:=(Complex.continuous_re.tendsto _).comp T
  have B:=(Complex.continuous_im.tendsto _).comp T
  rw [(full_diffusive_fourier_parts a r).1] at A
  rw [(full_diffusive_fourier_parts a r).2] at B
  exact ⟨A,B⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
