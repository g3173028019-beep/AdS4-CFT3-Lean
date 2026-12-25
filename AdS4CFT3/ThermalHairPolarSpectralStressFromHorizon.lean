import AdS4CFT3.ThermalHairPolarSpectralIncomingBoundary
import AdS4CFT3.ThermalHairPolarSpectralBrownYork

/-!
# From prescribed advanced horizon amplitudes to the full holographic stress germ

The complex parameter neighborhood, advanced radial packet and all five
counterterm readouts are constructed from *the same* finite-hair exterior
profiles. There is no separately prescribed family of response columns.
The center may be on the imaginary axis, including zero; it is only
source normalization, not the ingoing columns, that can be singular there.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real FiniteTransfer Frequency UniformBoundary
open scoped Topology

theorem true_incoming_stress {R b k d₀ p₀ p₁ l B₀ U₀ g γ lam : ℝ} {d s φ p τ : ℝ→ℝ}
    (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (rb : R<b) (lp : 0<lam) {z₀ : ℂ} (hz : 0≤z₀.re)
    (F : GeometricRates d s (fun r=>deriv s r+s r*(deriv d r/d r)) φ p)
    (exterior : ∀a,R<a → RealExterior a d s (fun r=>deriv s r+s r*(deriv d r/d r)) φ p g)
    (constraint : ∀a,R<a → ArealDensity a γ d s (fun r=>deriv s r+s r*(deriv d r/d r)) p) :
    ∃G : HorizonMetric R b k d s,∃t,∃rt : R<t,∃tb : t≤b,∃x : Domain R t,∃ax : R<(x:ℝ),
      ∀C V : ℂ,∃S : ℂ→Seed R t,AnalyticSeedAt S z₀ ∧
        (∀ᶠ z in 𝓝 z₀,SeedODE rt (restrictChart tb (canonicalSlab H G)) d s k γ lam z C V (S z) ∧
          ∀T,SeedODE rt (restrictChart tb (canonicalSlab H G)) d s k γ lam z C V T → T=S z) ∧
        let Y:=(exterior x ax).propagated γ lam (spectralJet S x s τ)
        let U:=channels d s Y
        U.IsAnalyticAt z₀ ∧
        (∀ᶠ z in 𝓝 z₀,Tendsto (fun r : ℝ=>(r:ℂ)^2*Y z r 1-2*z*(r:ℂ)*U.m z) atTop (𝓝 (U.j z)) ∧
          Tendsto (fun r=>shearCut Y r z) atTop (𝓝 (U.h z))) ∧
        ∀A B κ : ℂ,∀μ : ℝ,AnalyticAt ℂ (U.dirFields γ lam A B μ) z₀ ∧
          AnalyticAt ℂ (U.mixFields γ lam A B κ μ) z₀ ∧ AnalyticAt ℂ (U.source κ μ) z₀ := by
  obtain ⟨G,t,rt,tb,A⟩:=from_true_horizon_limits H rb (γ:=γ) lp hz
  let a:=(R+t)/2
  have h:R<a:=by dsimp [a];linarith
  have u:a<t:=by dsimp [a];linarith
  let x:Domain R t:=⟨a,h.le,u.le⟩
  refine ⟨G,t,rt,tb,x,h,?_⟩
  intro C V
  obtain ⟨S,j,e⟩:=A C V
  have seed:=real_ingoing_jet_analytic j x (s x) (τ x)
  obtain ⟨T,lim⟩:=(exterior x h).five_counterterm_channels (constraint x h) F (lam:=lam) seed
  exact ⟨S,j,e,T,lim,fun A₀ B₁ κ μ=>BoundaryChannels.all_stress_analytic T γ lam A₀ B₁ κ μ⟩

#print axioms true_incoming_stress
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
