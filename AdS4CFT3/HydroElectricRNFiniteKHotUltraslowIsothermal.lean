import AdS4CFT3.HydroElectricRNFiniteKHotDiffusiveAllRatios
/-! Uniform actual isothermal threshold on all causal ultraslow paths. -/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotDarboux HomogeneousStatic Polar HotPhotonHydro

theorem actual_hot_ultraslow_isothermal_all_paths {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a ν:ℝ} (ha:0<a) (hot:a<3) (ν0:ν≠0) {K:ι→ℝ} {s:ι→ℂ}
    (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) (R:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 0)):
    Tendsto (fun i=> -(K i:ℂ)*(densityCurve ha.le hot (Kpos i) ν (s i)).densityElectric) l
      (𝓝 (isothermalSusceptibility a:ℂ)):=by
  have B:Tendsto (fun i=>(K i:ℂ)*(densityCurve ha.le hot (Kpos i) ν (s i)).densityElectric) l
    (𝓝 (limitingIncoherentPolar a 0-2*(gamma a:ℂ))):=
    (actual_hot_full_diffusive_matrix_all_ratios ha hot ν0 Kpos KL SL S R
      (show (0:ℂ)∈closedRight from by simp [closedRight])).2.2.2
  have T:=B.neg
  have A:-(limitingIncoherentPolar a 0-2*(gamma a:ℂ))=(isothermalSusceptibility a:ℂ):=by
    have H:(isothermalSusceptibility a:ℂ)=(incSusceptibility a:ℂ)+2*(gamma a:ℂ):=by
      exact_mod_cast susceptibility_sound_diffusion_decomposition ha hot
    rw [H]
    unfold limitingIncoherentPolar incSusceptibility opticalIncoherentResidue
    push_cast
    simp only [zero_add,neg_div,neg_sub,neg_neg]
    ring
  rw [A] at T
  simpa only [neg_mul] using T

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
