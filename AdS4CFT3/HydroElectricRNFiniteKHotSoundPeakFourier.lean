import AdS4CFT3.HydroElectricRNFiniteKHotSoundPeakPhysical
/-!
# Physical sound resonance line shape and shear/sound attenuation relation
For real ε>0 and a real frequency detuning rε² around
ω=±ε/√2, the exact hot RN longitudinal electric
admittance tends after ε² scaling to a positive
Lorentzian with width Γ=1/(2c₀), exactly one half
the already derived transverse shear diffusivity.
This is the genuine real-frequency dissipative response,
not the position of a hypothesized lower-half-plane pole.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HomogeneousStatic Polar

def conformalSoundEll (sign:ℝ):ℂ:=realAxis (sign/Real.sqrt 2)

lemma conformal_sound_ell_square {sign:ℝ} (S:sign^2=1):
    (conformalSoundEll sign)^2= -1/2:=by
  have h:Real.sqrt (2:ℝ)≠0:=by positivity
  have E:(sign/Real.sqrt 2)^2=1/2:=by
    rw [div_pow,S,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
  unfold conformalSoundEll realAxis
  have A:((sign/Real.sqrt 2:ℝ):ℂ)^2=1/2:=by exact_mod_cast E
  calc
    _=I^2*(((sign/Real.sqrt 2:ℝ):ℂ)^2):=by ring
    _= -1/2:=by rw [I_sq,A];ring

lemma conformal_sound_ell_re (sign:ℝ):(conformalSoundEll sign).re=0:=by
  unfold conformalSoundEll realAxis
  simp [Complex.mul_re]

lemma sound_peak_real {a r:ℝ}:
    ((gamma a:ℂ)/(2*(realAxis r+(soundAttenuation a:ℂ)))).re=
      gamma a*soundAttenuation a/(2*(soundAttenuation a^2+r^2)):=by
  rw [div_mul_eq_div_div]
  have E:(gamma a:ℂ)/2=((gamma a/2:ℝ):ℂ):=by push_cast;rfl
  rw [E]
  simp [realAxis,Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.normSq_apply] <;> ring

theorem actual_hot_sound_fourier_Lorentzian {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {ν:ℝ} (ν0:ν≠0) {ε:ι→ℝ} (P:∀i,0<ε i) (EL:Tendsto ε l (𝓝 0))
    {sign:ℝ} (S:sign^2=1) (r:ℝ):
    let K:=fun i=>ε i^2
    let s:=fun i=>acousticFrequency (ε i) (conformalSoundEll sign) (realAxis r)
    let R:=fun i=>densityCurve ha.le hot (sq_pos_of_pos (P i)) ν (s i)
    Tendsto (fun i=>((K i:ℂ)*(-s i*(R i).densityElectric)).re) l
      (𝓝 (gamma a*soundAttenuation a/(2*(soundAttenuation a^2+r^2)))) :=by
  have C:0≤(realAxis r).re:=realAxis_mem r
  have T:=actual_hot_longitudinal_sound_peak ha hot ν0 P EL (conformal_sound_ell_square S)
    (conformal_sound_ell_re sign) C
  have H:=(Complex.continuous_re.tendsto _).comp T
  rw [sound_peak_real] at H
  exact H

theorem sound_peak_positive {a:ℝ} (ha:0<a) (hot:a<3) (r:ℝ):
    0<gamma a*soundAttenuation a/(2*(soundAttenuation a^2+r^2)):=by
  have D:=sound_attenuation_positive ha.le
  have G:0<gamma a:=by unfold gamma c0;positivity
  positivity

lemma sound_width_half_shear (a:ℝ):
    2*soundAttenuation a=1/c0 a:=by
  unfold soundAttenuation
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
