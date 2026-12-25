import AdS4CFT3.HydroElectricRNFiniteKHotPolarSoundScaling
/-!
# Actual conformal acoustic rays s=ell√K

At a fixed nonzero causal velocity ratio ell away from
ell²+1/2=0, both hot polar masters have genuine
hydrodynamic sound-ray limits. The excluded physical
Fourier rays r=±1/√2 are exactly the acoustic singular
rays of the leading denominator, not claimed by this
limit theorem to be finite-momentum poles.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro

theorem actual_hot_polar_fixed_sound_ray {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0))
    {ell:ℂ} (Lc:ell∈closedRight) (e0:ell≠0) (acoustic:ell^2+1/2≠0):
    let s:=fun i=>ell*(Real.sqrt (K i):ℂ)
    Tendsto (fun i=>(K i:ℂ)^2*trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) (s i)) l
      (𝓝 (-(c0 a:ℂ)/(ell^2+1/2)))∧
    Tendsto (fun i=>(K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (s i)) l
      (𝓝 0):=by
  let k:=fun i=>(Real.sqrt (K i):ℂ)
  let s:=fun i=>ell*k i
  have k0:∀i,k i≠0:=fun i=>ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (Kpos i)).ne'
  have Sq:∀i,k i^2=(K i:ℂ):=fun i=>by
    unfold k
    exact_mod_cast Real.sq_sqrt (Kpos i).le
  have kL:Tendsto k l (𝓝 0):=by
    have T:=Real.continuous_sqrt.continuousAt.tendsto.comp KL
    rw [Real.sqrt_zero] at T
    simpa only [ofReal_zero,Function.comp_def,k] using (Complex.continuous_ofReal.tendsto 0).comp T
  have SL:Tendsto s l (𝓝 0):=by simpa only [mul_zero,s] using kL.const_mul ell
  have SN:∀ᶠ i in l,s i≠0:=Eventually.of_forall (fun i=>mul_ne_zero e0 (k0 i))
  have S:∀ᶠ i in l,s i∈closedRight:=Eventually.of_forall (fun i=>by
    change 0≤(ell*k i).re
    change 0≤ell.re at Lc
    unfold k
    simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonneg Lc (Real.sqrt_nonneg _))
  have ratio:Tendsto (fun i=>(K i:ℂ)/s i) l (𝓝 0):=by
    have T:Tendsto (fun i=>k i/ell) l (𝓝 0):=by simpa only [zero_div] using kL.div_const ell
    apply T.congr'
    exact Eventually.of_forall (fun i=>by
      change k i/ell=(K i:ℂ)/(ell*k i)
      rw [←Sq i]
      field_simp [k0 i,e0] <;>ring)
  have square:Tendsto (fun i=>s i^2/(K i:ℂ)) l (𝓝 (ell^2)):=by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun i=>by
      change ell^2=(ell*k i)^2/(K i:ℂ)
      rw [mul_pow,Sq i,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (Kpos i).ne')])
  exact actual_hot_polar_sound_scaling ha hot Kpos (pow_ne_zero 2 e0) acoustic KL SL S SN ratio square

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
