import AdS4CFT3.HydroElectricRNFiniteKHotSoundPeakMatrix
/-!
# Actual CFT longitudinal electric resonance peak and sound attenuation
The same finite-temperature RN causal master graph has
positive-root acoustic enhancement ε⁵P₊ and vanishing
ε²P₋. Its true physical longitudinal admittance −s times
the density-electric readout therefore has the exact
resonant profile ε² L→γ/[2(d+Γ)] for s=ε(ell+d ε).
For ell=−i/√2 and d=−ir this is the genuine physical
Lorentzian sound peak with width Γk² and positive weight.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotDarboux HomogeneousStatic Polar

theorem actual_hot_longitudinal_sound_peak {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {ν:ℝ} (ν0:ν≠0) {ε:ι→ℝ} (P:∀i,0<ε i) (EL:Tendsto ε l (𝓝 0))
    {ell d:ℂ} (L:ell^2= -1/2) (LR:ell.re=0) (D:0≤d.re):
    let K:=fun i=>ε i^2
    let s:=fun i=>acousticFrequency (ε i) ell d
    let R:=fun i=>densityCurve ha.le hot (sq_pos_of_pos (P i)) ν (s i)
    Tendsto (fun i=>(K i:ℂ)*(-s i*(R i).densityElectric)) l
      (𝓝 ((gamma a:ℂ)/(2*(d+(soundAttenuation a:ℂ))))) :=by
  let K:=fun i=>ε i^2
  let s:=fun i=>acousticFrequency (ε i) ell d
  let R:=fun i=>densityCurve ha.le hot (sq_pos_of_pos (P i)) ν (s i)
  let w:=2*ell*(d+(soundAttenuation a:ℂ))
  have A:Tendsto (fun i=>(ε i:ℂ)^3*(R i).densityElectric) l (𝓝 (-(gamma a:ℂ)/w)):=
    (actual_hot_sound_peak_density_matrix ha hot ν0 P EL L LR D).2.2.2
  have EC:Tendsto (fun i=>(ε i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp EL
  have Z:Tendsto (fun i=>-(ell+d*(ε i:ℂ))) l (𝓝 (-ell)):=by
    simpa only [mul_zero,add_zero] using ((EC.const_mul d).const_add ell).neg
  have T:=Z.mul A
  have en:=acoustic_ell_ne L
  have dn:d+(soundAttenuation a:ℂ)≠0:=by
    intro H
    have E:=congrArg Complex.re H
    simp only [add_re,ofReal_re,zero_re] at E
    linarith [sound_attenuation_positive ha.le]
  have E:-ell*(-(gamma a:ℂ)/w)=(gamma a:ℂ)/(2*(d+(soundAttenuation a:ℂ))):=by
    unfold w
    field_simp [en,dn] <;>ring
  rw [E] at T
  apply T.congr'
  exact Eventually.of_forall (fun i=>by
    change -(ell+d*(ε i:ℂ))*((ε i:ℂ)^3*(R i).densityElectric)=(K i:ℂ)*(-s i*(R i).densityElectric)
    unfold K s acousticFrequency
    push_cast
    ring)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
