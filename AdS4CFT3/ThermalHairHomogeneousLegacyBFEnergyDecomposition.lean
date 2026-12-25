import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalEnergyCutoffJet
import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalBFParameterJets

/-! # Exact nonlinear counterterm cancellation in the original real chart

Write X=α L+B for the actual ordinary BF-scaled scalar,
L=log(r/μ). The literal physical finite energy cutoff
m/γ+(3/4−1/(2L))X² equals
  [m/γ+3X²/4−α²L/2] − α B − B²/(2L).
This is an exact identity at every positive radius with
L≠0, not only an asymptotic leading term. It isolates
the genuine finite mass-subtracted profile and bounded
compact multiplication terms used for ordinary first-law
variation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Complex
open Polar.Flux.DynamicChart

def legacyBFMassLogSubtracted (μ γ:ℝ) (m φ:QBFArealChart→ℝ) (α:ℝ→ℝ) (s r:ℝ):ℂ:=
  (m (s,r):ℂ)/(γ:ℂ)+(3/4:ℂ)*(legacyOriginalBFValue φ s r)^2-
    (α s:ℂ)^2*dynBFLog μ r/2

theorem legacy_original_energy_cutoff_BF_exact
    {μ γ s r:ℝ} (rp:0<r)
    {m φ:QBFArealChart→ℝ} {α:ℝ→ℝ} {B:ℂ}
    (L:dynBFLog μ r≠0) (X:legacyOriginalBFValue φ s r=(α s:ℂ)*dynBFLog μ r+B):
    legacyOriginalComplexEnergyCutoff μ γ m φ s r=
      legacyBFMassLogSubtracted μ γ m φ α s r-(α s:ℂ)*B-
        (2*dynBFLog μ r)⁻¹*B^2:=by
  have M:actualArealMassAt r (qBFMetricBlack m s r:ℂ)=(m (s,r):ℂ):=by
    unfold actualArealMassAt qBFMetricBlack
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr rp.ne'] <;> ring
  unfold legacyOriginalComplexEnergyCutoff actualStaticCutoffEnergy
  rw [M]
  change (m (s,r):ℂ)/(γ:ℂ)+(3/4-1/(2*dynBFLog μ r))*(legacyOriginalBFValue φ s r)^2=_
  unfold legacyBFMassLogSubtracted
  rw [X]
  field_simp [L] <;> ring

#print axioms legacy_original_energy_cutoff_BF_exact
end AdS4CFT3.Scalar.Thermal.Homogeneous
