import AdS4CFT3.HydroDensitySpectralRays
import AdS4CFT3.HydroDensityLandauPlaczek
import AdS4CFT3.HydroDensitySpectrumBound
import AdS4CFT3.HydroIsothermalResponse

/-!
# RN adapter: Einstein–Maxwell absorption to thermal density fluctuations

This adapter requires the project Volterra/polar modules. It couples their
two actual radial limits, not hypotheses postulating their final thermal
weights, to the independently checked KMS and spectral integration results.
-/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology ENNReal
namespace AdS4CFT3.Planar.Hydro.Spectral
open Charge

theorem rn_absorptive_rays {a : ℝ} (h : 0<a) (ha : a<3)
    {ν : ℂ} (nn : ν≠0) :
    AbsorptiveRays (electric h ha ν) (RN.horizonOverlap a) (RN.soundWeight a)
      (RN.diffWidth a) (RN.soundWidth a) := by
  have D : Charge.dc a = RN.diffWidth a := dc_formula h
  have G : Density.gam a = RN.soundWidth a := by
    unfold Density.gam RN.soundWidth diff
    field_simp [show 1+a≠0 by positivity]; ring
  refine ⟨?_,?_⟩
  · intro u
    rw [←D]
    exact heat_rn_absorption h ha nn u
  · intro c cs u
    rw [←G]
    exact sound_rn_absorption h ha nn cs u

theorem measured_central_line {a β : ℝ} (h : 0<a) (ha : a<3) (hb : 0<β)
    {ν : ℂ} (nn : ν≠0) {u : ℝ} (un : u≠0)
    {S B : ℝ → ℝ → ℝ} (H : thermalMeasurement (electric h ha ν) β S B) :
    Tendsto (fun q : ℝ => q^2*S q (heatFreq u q)) realPunct
      (𝓝 (rayleigh β (RN.horizonOverlap a) (RN.diffWidth a) u)) :=
  central_line (rn_absorptive_rays h ha nn) (RN.diff_width_pos h) hb un H

theorem measured_side_line {a β c : ℝ} (h : 0<a) (ha : a<3) (hb : 0<β)
    {ν : ℂ} (nn : ν≠0) (cs : c^2=1/2) (u : ℝ)
    {S B : ℝ → ℝ → ℝ} (H : thermalMeasurement (electric h ha ν) β S B) :
    Tendsto (fun q : ℝ => q^2*S q (soundFreq c u q)) realPunct
      (𝓝 (brillouin β (RN.soundWeight a) (RN.soundWidth a) u)) :=
  side_line (rn_absorptive_rays h ha nn) (RN.sound_width_pos h) hb cs u H

/-- This right-hand side uses the independent derivative of the charged
equation of state at fixed temperature. The r_h/g² factors restore units. -/
theorem physical_profile_area {Q r g β : ℝ} (qp : 0<Q) (rp : 0<r)
    (gn : g≠0) (hot : Q^2<3) (hb : 0<β) :
    r/g^2*((RN.centralArea (Q^2) β+2*RN.sideArea (Q^2) β)/(2*π)) =
      (deriv (fun t => Thermo.rho (Q+t) (Thermo.rt Q r t) g) 0 /
       deriv (fun t => Thermo.chemical (Q+t) (Thermo.rt Q r t)) 0) / β := by
  rw [RN.total_area_normalised (sq_pos_of_pos qp) hb,Thermo.independently_measured rp hot gn]
  unfold RN.isoSuscept Thermo.chiT
  field_simp [gn,hb.ne',show 3+Q^2≠0 by positivity]

end AdS4CFT3.Planar.Hydro.Spectral
