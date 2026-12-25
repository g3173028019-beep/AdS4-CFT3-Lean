import AdS4CFT3.HydroElectricRNFiniteKHotSoundPeakRows
import AdS4CFT3.HydroElectricRNFiniteKHotLongitudinalSoundReadoutLimits
import AdS4CFT3.HydroElectricRNFiniteKHotSoundAttenuationMinus
/-!
# Actual four-density RN acoustic resonance matrix
At the resonant scale every nonlocal physical density row
has ε³ enhancement, with uniform damped denominator
w=2ell(d+Γ). Here Γ=1/(2c₀) and both radial master
amplitudes are the genuinely solved causal physical ones.
The energy/charge mixing amplitudes and exact metric-charge
contact are retained.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotDarboux HomogeneousStatic Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_hot_sound_peak_density_matrix {ι:Type*} {l:Filter ι} {a ν:ℝ}
    (ha:0<a) (hot:a<3) (ν0:ν≠0) {ε:ι→ℝ} (P:∀i,0<ε i) (EL:Tendsto ε l (𝓝 0))
    {ell d:ℂ} (L:ell^2= -1/2) (LR:ell.re=0) (D:0≤d.re):
    let K:=fun i=>ε i^2
    let s:=fun i=>acousticFrequency (ε i) ell d
    let R:=fun i=>densityCurve ha.le hot (sq_pos_of_pos (P i)) ν (s i)
    let w:=2*ell*(d+(soundAttenuation a:ℂ))
    Tendsto (fun i=>(ε i:ℂ)^3*(R i).energyMetric) l (𝓝 (-(c0 a:ℂ)/(6*w)))∧
    Tendsto (fun i=>(ε i:ℂ)^3*(R i).energyElectric) l (𝓝 (-4*(ν:ℂ)/(3*w)))∧
    Tendsto (fun i=>(ε i:ℂ)^3*((R i).densityMetric-(a:ℂ)/(2*(ν:ℂ)*(K i:ℂ)))) l
      (𝓝 (-(a:ℂ)/(2*(ν:ℂ)*w)))∧
    Tendsto (fun i=>(ε i:ℂ)^3*(R i).densityElectric) l (𝓝 (-(gamma a:ℂ)/w)):=by
  let K:=fun i=>ε i^2
  let k:=fun i=>(ε i:ℂ)
  let s:=fun i=>acousticFrequency (ε i) ell d
  let r:=fun i=>(rootP a (K i):ℂ)
  let m:=fun i=>(rootM a (K i):ℂ)
  let X:=fun i=>trueHotPolarPlusTrace a (K i) ha.le hot (sq_pos_of_pos (P i)) (s i)
  let Y:=fun i=>trueHotPolarMinusTrace a (K i) ha.le hot (sq_pos_of_pos (P i)) (s i)
  let w:=2*ell*(d+(soundAttenuation a:ℂ))
  let R:=fun i=>densityCurve ha.le hot (sq_pos_of_pos (P i)) ν (s i)
  have EC:Tendsto k l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero,k] using (Complex.continuous_ofReal.tendsto 0).comp EL
  have KL:Tendsto K l (𝓝 0):=by simpa only [K,zero_pow (by norm_num:2≠0)] using EL.pow 2
  have RP:Tendsto r l (𝓝 (c0 a:ℂ)):=by
    have H:Tendsto (fun i=>rootP a (K i)) l (𝓝 (rootP a 0)):=((rootP_cont a).tendsto 0).comp KL
    rw [rootP_zero ha.le] at H
    exact (Complex.continuous_ofReal.tendsto _).comp H
  have RM:Tendsto m l (𝓝 0):=by
    have H:Tendsto (fun i=>rootM a (K i)) l (𝓝 (rootM a 0)):=((rootM_cont a).tendsto 0).comp KL
    rw [rootM_zero ha.le] at H
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp H
  have DEL:Tendsto (fun i=>(delta a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [delta,ofReal_sub,sub_zero] using RP.sub RM
  have k2:∀i,(K i:ℂ)=k i^2:=by intro i;unfold K k;push_cast;rfl
  have A:Tendsto (fun i=>k i^5*X i) l (𝓝 (-(c0 a:ℂ)/w)):=
    actual_hot_sound_attenuated_polar ha hot P EL L LR D
  have B:Tendsto (fun i=>(K i:ℂ)*Y i) l (𝓝 0):=actual_hot_sound_resonant_minus ha hot P EL L LR D
  have U:Tendsto (fun i=>(K i:ℂ)^2*(k i*X i)) l (𝓝 (-(c0 a:ℂ)/w)):=
    A.congr' (Eventually.of_forall (fun i=>by rw [k2];ring))
  have V:Tendsto (fun i=>(K i:ℂ)*(k i*Y i)) l (𝓝 0):=by
    have H:=EC.mul B
    simp only [mul_zero] at H
    exact H.congr' (Eventually.of_forall (fun i=>by ring))
  have H:=sound_readout_limits ha ν0 (acoustic_denominator_nonzero ha.le L D)
    (Eventually.of_forall (fun i=>sq_pos_of_pos (P i))) KL RP RM DEL U V
  let F:=fun i=>Longitudinal.response (a:ℂ) (K i:ℂ) (ν:ℂ) (r i) (m i) (k i*X i) (k i*Y i)
  have Lrows:∀i,(K i:ℂ)*(F i).energyMetric=k i^3*(R i).energyMetric∧
      (K i:ℂ)*(F i).energyElectric=k i^3*(R i).energyElectric∧
      (K i:ℂ)*((F i).densityMetric-(a:ℂ)/(2*(ν:ℂ)*(K i:ℂ)))=
        k i^3*((R i).densityMetric-(a:ℂ)/(2*(ν:ℂ)*(K i:ℂ)))∧
      (K i:ℂ)*(F i).densityElectric=k i^3*(R i).densityElectric:=
    fun i=>sound_peak_rows_exact a (k i) (K i) ν (r i) (m i) (X i) (Y i) (k2 i)
  have C1:Tendsto (fun i=>(K i:ℂ)*(F i).energyMetric) l (𝓝 (-(c0 a:ℂ)/(6*w))):=H.1
  have C2:Tendsto (fun i=>(K i:ℂ)*(F i).energyElectric) l (𝓝 (-4*(ν:ℂ)/(3*w))):=H.2.1
  have C3:Tendsto (fun i=>(K i:ℂ)*((F i).densityMetric-(a:ℂ)/(2*(ν:ℂ)*(K i:ℂ)))) l
      (𝓝 (-(a:ℂ)/(2*(ν:ℂ)*w))):=H.2.2.1
  have C4:Tendsto (fun i=>(K i:ℂ)*(F i).densityElectric) l (𝓝 (-(gamma a:ℂ)/w)):=H.2.2.2
  refine ⟨?_,?_,?_,?_⟩
  · exact C1.congr' (Eventually.of_forall (fun i=>(Lrows i).1))
  · exact C2.congr' (Eventually.of_forall (fun i=>(Lrows i).2.1))
  · exact C3.congr' (Eventually.of_forall (fun i=>(Lrows i).2.2.1))
  · exact C4.congr' (Eventually.of_forall (fun i=>(Lrows i).2.2.2))

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
