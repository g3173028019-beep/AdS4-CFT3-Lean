import AdS4CFT3.HydroElectricRNFiniteKHotSoundResonantAxial
/-! Actual resonant hot polar trace from the exact paired radial source equation.
The positive causal acoustic ray with s=ell ε+d ε² has true
ε⁵P₊→−c₀/[2ell(d+Γ)], Γ=1/(2c₀), with no lower-half-plane
continuation premise. -/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotDarboux HomogeneousStatic Polar
theorem actual_hot_sound_attenuated_polar {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {ε:ι→ℝ} (P:∀i,0<ε i) (EL:Tendsto ε l (𝓝 0))
    {ell d:ℂ} (L:ell^2= -1/2) (LR:ell.re=0) (D:0≤d.re):
    let K:=fun i=>ε i^2
    let s:=fun i=>acousticFrequency (ε i) ell d
    Tendsto (fun i=>(ε i:ℂ)^5*trueHotPolarPlusTrace a (K i) ha.le hot (sq_pos_of_pos (P i)) (s i)) l
      (𝓝 (-(c0 a:ℂ)/(2*ell*(d+(soundAttenuation a:ℂ))))) :=by
  let K:=fun i=>ε i^2
  let s:=fun i=>acousticFrequency (ε i) ell d
  let p:=fun i=>(rootP a (K i):ℂ)
  let g:=fun i=>FiniteKStability.greenCurve a (K i) (rootP a (K i)) ha.le hot (s i)
  let r:=fun i=>trueHotPolarPlusTrace a (K i) ha.le hot (sq_pos_of_pos (P i)) (s i)
  have EC:Tendsto (fun i=>(ε i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp EL
  have KL:Tendsto K l (𝓝 0):=by simpa only [K,zero_pow (by norm_num:2≠0)] using EL.pow 2
  have PL:Tendsto p l (𝓝 (c0 a:ℂ)):=by
    have H:Tendsto (fun i=>rootP a (K i)) l (𝓝 (rootP a 0)):=((rootP_cont a).tendsto 0).comp KL
    rw [rootP_zero ha.le] at H
    exact (Complex.continuous_ofReal.tendsto _).comp H
  have G:Tendsto (fun i=>(ε i:ℂ)*g i) l (𝓝 (1/ell)):=
    actual_hot_sound_resonant_axial ha.le hot P EL L LR D
  apply acoustic_scaled_response_limit ha.le L D EC PL G
  exact Eventually.of_forall (fun i=>by
    have kp:0<K i:=sq_pos_of_pos (P i)
    have e:(ε i:ℂ)≠0:=ofReal_ne_zero.mpr (P i).ne'
    have pp:0<rootP a (K i):=lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha.le kp.le).2.1
    have pn:p i≠0:=ofReal_ne_zero.mpr pp.ne'
    have S:=acoustic_frequency_causal (ε i) (P i) LR D
    have B: (b (K i) (rootP a (K i)):ℂ)=(ε i:ℂ)^4/(2*p i):=by
      unfold b p K
      push_cast
      ring
    have H:=true_hot_plus_trace_identity ha hot kp S
    change ((b (K i) (rootP a (K i)):ℂ)*g i-(K i:ℂ)/2-s i^2)*r i=
      (b (K i) (rootP a (K i)):ℂ)+((rootP a (K i)/K i:ℝ):ℂ)-g i at H
    rw [B] at H
    have E:(K i:ℂ)=(ε i:ℂ)^2:=by unfold K;push_cast;rfl
    have J:((rootP a (K i)/K i:ℝ):ℂ)=p i/(ε i:ℂ)^2:=by push_cast;rw [E]
    rw [E,J] at H
    exact acoustic_exact_scaled_equation e pn L H)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
