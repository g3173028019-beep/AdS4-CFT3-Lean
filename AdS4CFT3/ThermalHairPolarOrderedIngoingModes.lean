import AdS4CFT3.ThermalHairPolarIngoingGlobalModes
import AdS4CFT3.ThermalHairPolarOrderedIndicial

/-!
# Regular longitudinal ingoing modes on the original finite-hair family

For every positive eigenvalue of the compact horizon scalar harmonic
and every right-half-plane spectral parameter (imaginary axis included),
the original four-dimensional Einstein-scalar equations have two freely
prescribable ingoing wave values. The chart is constructed from the
actual metric and potential; the resulting solution extends through
the entire open exterior. This imposes no AdS source condition.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Polar Polar.Hamilton Polar.Ingoing Set Filter
open scoped Topology

theorem actual_ordered_longitudinal_ingoing (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F;let Φ:=qThermalHessianPhi g γ a;let τ:=qArealTortoise R D F
    ∀ (lam : ℝ) (z : ℂ),0<lam → 0≤z.re → ∀ C V : ℂ,∃ w : ℝ→Vec,
      GlobalSeed g γ R lam D S Φ τ z C V w ∧
      Tendsto (fun t=>projectActual S τ z w t 0) (𝓝[>]R) (𝓝 C) ∧
      Tendsto (fun t=>projectActual S τ z w t 1) (𝓝[>]R) (𝓝 V) := by
  filter_upwards [actual_ordered_positive_redshift g γ,actual_ordered_polar_background g γ,
    actual_ordered_shear_geometry g γ,qThermal_path g γ] with a hZ A G path
  dsimp only;intro lam z lp hz
  have Z:=fun r (e : qTR g γ a<r)=>(hZ r e).2
  have P:=fun r (e : qTR g γ a<r)=>path.2.self_of_nhds.scalar r e
  have PP:=fun r (e : qTR g γ a<r)=>path.2.self_of_nhds.scalar₂ r e
  have d:0<qOrderedHorizonLapse g γ a:=Real.exp_pos _
  have v:=qWPV_value_limitH (a:=id) (qTY g γ) path.1.radius
  have p:=qWPV_deriv_limitH (a:=id) (qTY g γ) path.1.radius
  obtain ⟨M⟩:=mother_exists A G d v p P PP Z lp hz
  intro C V
  obtain ⟨w,H⟩:=global_two_input M A G d p Z P PP hz C V
  exact ⟨w,H,H.traces⟩

#print axioms actual_ordered_longitudinal_ingoing
end AdS4CFT3.Scalar.Thermal
