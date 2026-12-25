import AdS4CFT3.HydroDensityActualThermal
import AdS4CFT3.HydroDensityStaticDispersion

/-!
# Observable finite-band concentration for the charged planar RN solution

The bulk construction determines a *germ* of the retarded correlator.
One must not apply an all-frequency dispersion relation to an arbitrary
totalization of that germ. Here the global response is an independent
argument and is only required to agree with the radial one locally.
Its high-frequency input is the unsubtracted dispersion relation used in
the preceding file. The static and three hydrodynamic limits themselves
are obtained independently from the radial solution.
-/
noncomputable section
open Real Complex Filter MeasureTheory Set
open scoped Topology ENNReal
namespace AdS4CFT3.Planar.Hydro.Spectral
open Charge

def sameResponse (f g : ℝ → ℝ → ℂ) : Prop :=
  ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), f p.1 p.2=g p.1 p.2

/-- Transport of the measured absorption limits needs only a neighbourhood,
not any identification of global analytic continuations. -/
theorem sameResponse.rays {f g : ℝ → ℝ → ℂ} {h b d γ : ℝ}
    (ext : sameResponse f g) (R : AbsorptiveRays g h b d γ) :
    AbsorptiveRays f h b d γ := by
  have qz : Tendsto (fun q : ℝ => q) realPunct (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · intro u
    have wz : Tendsto (heatFreq u) realPunct (𝓝 0) := by
      change Tendsto (fun q : ℝ => q^2*u) _ _
      simpa using (qz.pow 2).mul_const u
    apply (R.heat u).congr'
    filter_upwards [(qz.prodMk_nhds wz).eventually ext] with q e using congrArg Complex.im e.symm
  · intro c cs u
    have wz : Tendsto (soundFreq c u) realPunct (𝓝 0) := by
      change Tendsto (fun q : ℝ => q*(c+q*u)) _ _
      simpa using qz.mul ((qz.mul_const u).const_add c)
    apply (R.sound cs u).congr'
    filter_upwards [(qz.prodMk_nhds wz).eventually ext] with q e
    exact congrArg (fun z : ℂ => q*z.im) e.symm

theorem sameResponse.static {f g : ℝ → ℝ → ℂ} (ext : sameResponse f g)
    {q : ℕ → ℝ} (qz : Tendsto q atTop (𝓝 0)) {χT : ℝ}
    (T : Tendsto (fun n => (g (q n) 0).re) atTop (𝓝 χT)) :
    Tendsto (fun n => (f (q n) 0).re) atTop (𝓝 χT) := by
  have p := qz.prodMk_nhds (tendsto_const_nhds (x:=(0:ℝ)))
  exact T.congr' ((p.eventually ext).mono fun _ e => congrArg Complex.re e.symm)

theorem rn_mass_thermodynamic {a β : ℝ} (ap : 0<a) (hb : 0<β) :
    (2*π/β)*RN.isoSuscept a =
      modeMass β (RN.horizonOverlap a) (RN.soundWeight a) (RN.diffWidth a) := by
  have e := RN.total_area_normalised ap hb
  rw [RN.central_area ap,RN.side_area ap] at e
  have e' := (div_eq_iff (by positivity : (2:ℝ)*π≠0)).mp e
  unfold modeMass
  rw [show (2*π/β)*RN.isoSuscept a=(RN.isoSuscept a/β)*(2*π) by ring,←e']
  ring

/-- The static susceptibility is computed at ω=0 as a radial observable;
no dispersion assumption enters this particular limit. -/
theorem rn_static_real {a : ℝ} (ap : 0<a) (hot : a<3) {ν : ℂ} (nn : ν≠0)
    {q : ℕ → ℝ} (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => (electric ap hot ν (q n) 0).re) atTop (𝓝 (RN.isoSuscept a)) := by
  have T := heat_rn_retarded ap hot nn 0
  simp only [mul_zero,Complex.ofReal_zero,sub_zero] at T
  have iden : 2*(DC.b a:ℂ)+(DC.h a:ℂ)^2/(dc a:ℂ) = (RN.isoSuscept a:ℂ) := by
    have sp := Density.split_eq ap
    have target : (RN.isoSuscept a:ℂ) = 1/(dc a:ℂ) := by
      rw [dc_formula ap]; unfold RN.isoSuscept
      push_cast; field_simp
    rw [target]
    linear_combination sp
  rw [iden] at T
  have qn : Tendsto q atTop realPunct :=
    tendsto_nhdsWithin_iff.mpr ⟨qz,Eventually.of_forall (fun n => (qp n).ne')⟩
  simpa only [Function.comp_def,Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp (T.comp qn)

/-- Actual RN source data fix the hydrodynamic part of the experiment.
The normalization, current sign and σ,pole widths are not inputs to the
user's thermal measurement. -/
theorem rn_run {a β c : ℝ} (ap : 0<a) (hot : a<3) (hb : 0<β) {ν : ℂ} (nn : ν≠0)
    (cp : 0<c) (cs : c^2=1/2) {f : ℝ → ℝ → ℂ} (ext : sameResponse f (electric ap hot ν))
    {S B : ℝ → ℝ → ℝ} (H : thermalMeasurement f β S B) {q : ℕ → ℝ}
    (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0)) (pos : ∀ n ω, 0≤S (q n) ω) :
    Run β (RN.horizonOverlap a) (RN.soundWeight a) (RN.diffWidth a) (RN.soundWidth a)
      c f S B q := by
  have bp : 0≤RN.soundWeight a := by unfold RN.soundWeight; positivity
  exact ⟨ext.rays (rn_absorptive_rays ap hot nn),hb,bp,RN.diff_width_pos ap,
    RN.sound_width_pos ap,cp,cs,H,qp,qz,pos⟩

/-- At every fixed positive bandwidth the raw, normalized measured
weight converges to T times the independently determined isothermal
susceptibility (with our angular-frequency measure dω/(2π)). -/
theorem rn_finite_band_fluctuation {a β c Ω : ℝ} (ap : 0<a) (hot : a<3)
    (hb : 0<β) (Ωp : 0<Ω) {ν : ℂ} (nn : ν≠0) (cp : 0<c) (cs : c^2=1/2)
    {f : ℝ → ℝ → ℂ} (ext : sameResponse f (electric ap hot ν))
    {S B : ℝ → ℝ → ℝ} (H : thermalMeasurement f β S B) {q : ℕ → ℝ}
    (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0)) (pos : ∀ n ω, 0≤S (q n) ω)
    (D : StaticDispersion β f S B q) (iS : ∀ n, IntegrableOn (S (q n)) (band Ω)) :
    Tendsto (fun n => irWeight Ω S (q n)/(2*π)) atTop (𝓝 (RN.isoSuscept a/β)) := by
  have run := rn_run ap hot hb nn cp cs ext H qp qz pos
  have z := run.band_limit Ωp D iS (ext.static qz (rn_static_real ap hot nn qp qz))
    (rn_mass_thermodynamic ap hb)
  have o := z.div_const (2*π)
  convert o using 2; field_simp [Real.pi_ne_zero,hb.ne']

end AdS4CFT3.Planar.Hydro.Spectral
