import AdS4CFT3.ThermalHairPolarGlobalCharacteristicIff
import AdS4CFT3.ThermalHairPolarFiniteFrequencyWindow
import AdS4CFT3.ThermalHairSchwarzGlobalHolomorphicStress

/-!
# Spectral exclusions stated directly for admissible homogeneous waves

Translate finite-window finiteness and the bald branch stability
bounds into the spectrum of all solutions of the actual horizon,
field and logarithmic boundary problem. No determinant hypothesis
is left in the statements. This does not claim exhaustion of
singular distributions at the future horizon or all gravitational
sectors by the nonexceptional polar harmonic.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex Window
open scoped Topology

namespace Window.StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem finite_admitted_growth_spectrum (F : GeometricRates d s Z φ p) (gp : 0<γ) (lp : 0<lam) (mp : 0<μ)
    (κ : ℝ) {a : ℝ} (pa : 0<a) (b : ℝ) :
    {z : ℂ | 0<z.re ∧ a≤‖z‖ ∧ ‖z‖≤b ∧ (H.admittedMode lam μ none z ∨ H.admittedMode lam μ (some κ) z)}.Finite:=by
  apply (H.finite_growth_annulus F gp lp mp κ pa b).subset
  intro z p
  obtain ⟨hz,a₀,b₀,n⟩:=p
  have e:=H.all_admitted_source_zeros F gp.le lp μ κ hz
  exact ⟨⟨hz.le,n.imp e.1.mpr e.2.mpr⟩,a₀,b₀⟩

end Window.StationaryHair

namespace Schwarz

theorem genuine_exponent_constraints {R γ lam μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (gp : 0≤γ)
    (lp : 0<lam) (mp : 0<μ) (g κ : ℝ) {z : ℂ} (hz : 0<z.re) :
    let H:=exactStationary rp hot g γ
    (H.admittedMode lam μ (some κ) z → z.im=0) ∧
      (H.admittedMode lam μ none z → z.im=0 ∧ z.re^2<1/2-lam ∧ 4*lam+9*R^2<6) :=by
  let H:=exactStationary rp hot g γ
  have a:=H.all_admitted_source_zeros (physical_rates R) gp lp μ κ hz
  have b:=canonical_growth_region rp hot gp lp mp g hz
  exact ⟨fun h=>b.1 κ (a.2.mpr h),fun h=>b.2 (a.1.mpr h)⟩

theorem no_admitted_growing_dirichlet {R γ lam μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (gp : 0≤γ)
    (lp : 0<lam) (mp : 0<μ) (g : ℝ) {z : ℂ} (hz : 0<z.re)
    (safe : z.im≠0 ∨ 1/2≤lam+z.re^2 ∨ 6≤4*lam+9*R^2) :
    ¬(exactStationary rp hot g γ).admittedMode lam μ none z :=by
  intro W;obtain ⟨i,t,q⟩:=(genuine_exponent_constraints rp hot gp lp mp g 0 hz).2 W
  rcases safe with p|p|p
  · exact p i
  · linarith
  · linarith

end Schwarz

#print axioms Window.StationaryHair.finite_admitted_growth_spectrum
#print axioms Schwarz.no_admitted_growing_dirichlet
end AdS4CFT3.Scalar.Thermal.Polar.Flux
