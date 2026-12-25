import AdS4CFT3.HydroElectricRNHotIsobaricDiffusionThermodynamics
/-!
# Independent RN static isothermal electric susceptibility
At unit horizon and fixed background temperature, the tangent
dh=2μ dμ/(3−μ²) differs from the isobaric tangent used for
incoherent diffusion. The resulting charge susceptibility
is χ_T=3(1+a)/(3+a), a genuine thermodynamic derivative.
Moreover χ_T=χ_inc+2γ, identifying the additional sound
background in the full longitudinal diffusive-scale response.
This thermodynamic equality by itself does not assert
interchange of the exact static radial and causal limits.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HomogeneousStatic

def isothermalHRate (μ v:ℝ):ℝ:=2*μ*v/(3-μ^2)
def chemTangent (μ dh v:ℝ):ℝ:=2*μ*dh+2*v
def isothermalSusceptibility (a:ℝ):ℝ:=c0 a/(3+a)

theorem isothermal_temperature_zero {μ:ℝ} (hot:μ^2<3) (v:ℝ):
    HasDerivAt (fun e=>planarTemperature4π (hLine (isothermalHRate μ v) e) (chargeLine μ v e)) 0 0:=by
  apply (temperature_tangent μ _ v).congr_deriv
  unfold isothermalHRate
  have T:3-μ^2≠0:=(sub_pos.mpr hot).ne'
  field_simp [T] <;>ring

theorem isothermal_tangent_unique {μ dh v:ℝ} (hot:μ^2<3)
    (H:HasDerivAt (fun e=>planarTemperature4π (hLine dh e) (chargeLine μ v e)) 0 0):
    dh=isothermalHRate μ v:=by
  have E: (3-μ^2)*dh-2*μ*v=0:=(temperature_tangent μ dh v).unique H
  have T:3-μ^2≠0:=(sub_pos.mpr hot).ne'
  unfold isothermalHRate
  apply (eq_div_iff T).mpr
  linarith

lemma isothermal_density_tangent {μ:ℝ} (hot:μ^2<3) (v:ℝ):
    densityTangent μ (isothermalHRate μ v) v=2*c0 (μ^2)*v/(3-μ^2):=by
  have T:3-μ^2≠0:=(sub_pos.mpr hot).ne'
  unfold densityTangent isothermalHRate c0
  field_simp [T] <;>ring

lemma isothermal_chemical_tangent {μ:ℝ} (hot:μ^2<3) (v:ℝ):
    chemTangent μ (isothermalHRate μ v) v=2*(3+μ^2)*v/(3-μ^2):=by
  have T:3-μ^2≠0:=(sub_pos.mpr hot).ne'
  unfold chemTangent isothermalHRate
  field_simp [T] <;>ring

theorem actual_isothermal_susceptibility {μ:ℝ} (hot:μ^2<3) (v:ℝ):
    densityTangent μ (isothermalHRate μ v) v=
      isothermalSusceptibility (μ^2)*chemTangent μ (isothermalHRate μ v) v:=by
  have T:3-μ^2≠0:=(sub_pos.mpr hot).ne'
  have A:3+μ^2≠0:=by positivity
  rw [isothermal_density_tangent hot,isothermal_chemical_tangent hot]
  unfold isothermalSusceptibility
  field_simp [T,A] <;>ring

theorem susceptibility_sound_diffusion_decomposition {a:ℝ} (ha:0<a) (hot:a<3):
    isothermalSusceptibility a=incSusceptibility a+2*gamma a:=by
  have C:c0 a≠0:=by unfold c0;positivity
  have A:3+a≠0:=by positivity
  rw [incSusceptibility_explicit ha hot]
  unfold isothermalSusceptibility gamma
  change c0 a/(3+a)=(3-a)^2/(c0 a*(3+a))+2*(4*a/c0 a)
  field_simp [C,A]
  unfold c0
  ring

theorem isothermal_susceptibility_positive {a:ℝ} (ha:0≤a):0 < isothermalSusceptibility a:=by
  unfold isothermalSusceptibility c0
  positivity

lemma isothermal_strictly_exceeds_incoherent {a:ℝ} (ha:0<a) (hot:a<3):
    incSusceptibility a < isothermalSusceptibility a:=by
  rw [susceptibility_sound_diffusion_decomposition ha hot]
  linarith [(hot_gamma_range ha hot).1]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
