import AdS4CFT3.HydroElectricRNFiniteKHotStaticPlusGap
import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentEinsteinPhysical
import AdS4CFT3.HydroElectricRNFiniteKHotDiffusiveReadoutLimits
import AdS4CFT3.HydroElectricRNHotIsothermalSusceptibility
/-!
# Actual RN static susceptibility equals independent isothermal derivative
The exact static positive master threshold −2c₀ and
the exact static negative master susceptibility −χ_inc
are independently solved on the genuine causal radial
boundary. The complete longitudinal static density-electric
row then obeys −K R_zz→χ_T=χ_inc+2γ=c₀/(3+a).
For physical ν=μ, this is the normalized original
Maxwell density response to the original static electric source.
No interchange with s/K≠0 limits is needed.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HotShearHydro HotDarboux HomogeneousStatic Polar

theorem actual_hot_static_full_density_matrix {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a ν:ℝ} (ha:0<a) (hot:a<3) (ν0:ν≠0) {K:ι→ℝ} (Kpos:∀i,0<K i)
    (KL:Tendsto K l (𝓝 0)):
    let R:=fun i=>densityCurve ha.le hot (Kpos i) ν 0
    Tendsto (fun i=>(K i:ℂ)*(R i).energyMetric) l (𝓝 (-(c0 a:ℂ)/3))∧
    Tendsto (fun i=>(K i:ℂ)*(R i).energyElectric) l (𝓝 (-8*(ν:ℂ)/3))∧
    Tendsto (fun i=>(K i:ℂ)*((R i).densityMetric-(a:ℂ)/(2*(ν:ℂ)*(K i:ℂ))))
      l (𝓝 (-(a:ℂ)/(ν:ℂ)))∧
    Tendsto (fun i=> -(K i:ℂ)*(R i).densityElectric) l (𝓝 (isothermalSusceptibility a:ℂ)):=by
  let P:=fun i=>trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) 0
  let M:=fun i=>trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) 0
  have RP:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    have H:Tendsto (fun i=>rootP a (K i)) l (𝓝 (rootP a 0)):=((rootP_cont a).tendsto 0).comp KL
    rw [rootP_zero ha.le] at H
    exact (Complex.continuous_ofReal.tendsto _).comp H
  have RM:Tendsto (fun i=>(rootM a (K i):ℂ)) l (𝓝 0):=by
    have H:Tendsto (fun i=>rootM a (K i)) l (𝓝 (rootM a 0)):=((rootM_cont a).tendsto 0).comp KL
    rw [rootM_zero ha.le] at H
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp H
  have D:Tendsto (fun i=>(delta a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [delta,ofReal_sub,sub_zero] using RP.sub RM
  have X:Tendsto (fun i=>(K i:ℂ)^2*P i) l (𝓝 (-2*(c0 a:ℂ))):=
    actual_hot_static_positive_polar_limit ha hot Kpos KL
  have Y:Tendsto (fun i=>(K i:ℂ)*M i) l (𝓝 (-(incSusceptibility a:ℂ))):=by
    have H:=(actual_hot_incoherent_static_susceptibility ha hot Kpos KL).neg
    simpa only [neg_mul,neg_neg] using H
  obtain ⟨A,B,C,F⟩:=diffusive_readout_limits ha ν0 (Eventually.of_forall Kpos) KL RP RM D X Y
  refine ⟨A,B,C,?_⟩
  have Q:Tendsto (fun i=>(K i:ℂ)*(densityCurve ha.le hot (Kpos i) ν 0).densityElectric) l
      (𝓝 (-(incSusceptibility a:ℂ)-2*(gamma a:ℂ))):=F
  have T:=Q.neg
  have E: -(-(incSusceptibility a:ℂ)-2*(gamma a:ℂ))=(isothermalSusceptibility a:ℂ):=by
    have H: (isothermalSusceptibility a:ℂ)=(incSusceptibility a:ℂ)+2*(gamma a:ℂ):=by
      exact_mod_cast susceptibility_sound_diffusion_decomposition ha hot
    rw [H]
    ring
  rw [E] at T
  simpa only [neg_mul] using T

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
