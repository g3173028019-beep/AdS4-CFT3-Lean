import AdS4CFT3.ThermalHairPolarSpectralBoundaryGerm
import AdS4CFT3.ThermalHairPolarMellinBackreaction

/-!
# Compact-sector ingoing-to-boundary frequency map from real background data

At an arbitrary Laplace center in the closed right half plane, solve the
nonextremal advanced system directly for two independent horizon inputs.
Matching is at a strictly interior radius. At that radius undo the
ingoing phase and construct the same global polynomial Cauchy solution
as at all subsequent cutoffs. The proof takes the actual ultraviolet
limits in frequency; it does not assume a boundary shooting matrix,
regular-normal inverse or uniform wave bounds.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real FiniteTransfer Frequency UniformBoundary
open scoped Topology

def realRay {a : ℝ} (f : ℝ→ℝ) (h : ContinuousOn f (Ici a)) : C(Ici a,ℂ) :=
  ⟨fun x=>(f x:ℂ),Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp h)⟩

def RealExterior.from_profiles {a g : ℝ} {d s Z φ p : ℝ→ℝ} (ap : 0<a)
    (lapse : ContinuousOn d (Ici a)) (speed : ContinuousOn s (Ici a)) (red : ContinuousOn Z (Ici a))
    (field : ContinuousOn φ (Ici a)) (slope : ContinuousOn p (Ici a))
    (speedPos : ∀r,a≤r → 0<s r) (redPos : ∀r,a≤r → 0<Z r) : RealExterior a d s Z φ p g where
  chart:=⟨realRay d lapse,realRay s speed,realRay Z red,realRay p slope,
    realRay (fun r=>quarticPrime g (φ r)) (by unfold quarticPrime;fun_prop),
    realRay (fun r=>quarticHessian g (φ r)) (by unfold quarticHessian;fun_prop),
    ap,fun x=>Complex.ofReal_ne_zero.mpr (speedPos x x.2).ne',fun x=>Complex.ofReal_ne_zero.mpr (redPos x x.2).ne'⟩
  realRows _:=⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def spectralJet {R b : ℝ} (S : ℂ→Seed R b) (x : Domain R b) (s τ : ℝ→ℝ) (z : ℂ) : Cell :=
  stationary x (s x:ℂ) z (Complex.exp (z*(τ x:ℂ))) (advancedAt (S z) x)

theorem source_of_seed {R b g : ℝ} {d s Z φ p τ : ℝ→ℝ} {z₀ : ℂ} {S : ℂ→Seed R b} (x : Domain R b)
    (A : AnalyticSeedAt S z₀) (G : RealExterior x.val d s Z φ p g) (F : GeometricRates d s Z φ p)
    (γ lam : ℝ) (κ : ℂ) :
    let Y:=G.propagated γ lam (spectralJet S x s τ)
    AnalyticAt ℂ (terminal (angularTrace Y)) z₀ ∧ AnalyticAt ℂ (terminal (slopeTrace Y)) z₀ ∧
    AnalyticAt ℂ (terminal (valueTrace Y)) z₀ ∧
    AnalyticAt ℂ (fun z=>κ*terminal (slopeTrace Y) z-terminal (valueTrace Y) z) z₀ :=
  G.true_boundary_germ F γ lam (real_ingoing_jet_analytic A x (s x) (τ x)) κ

theorem from_simple_horizon_through_infinity {R b k d₀ p₀ p₁ l B₀ U₀ g γ lam : ℝ} {d s φ p τ : ℝ→ℝ}
    (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (rb : R<b) (lp : 0<lam) {z₀ : ℂ} (hz : 0≤z₀.re)
    (F : GeometricRates d s (fun r=>deriv s r+s r*(deriv d r/d r)) φ p)
    (exterior : ∀a,R<a → RealExterior a d s (fun r=>deriv s r+s r*(deriv d r/d r)) φ p g) :
    ∃G : HorizonMetric R b k d s,∃t,∃rt : R<t,∃tb : t≤b,∃x : Domain R t,∃ax : R<(x:ℝ),
    ∀C V : ℂ,∃S : ℂ→Seed R t,AnalyticSeedAt S z₀ ∧
      (∀ᶠ z in 𝓝 z₀,SeedODE rt (restrictChart tb (canonicalSlab H G)) d s k γ lam z C V (S z) ∧
        ∀T,SeedODE rt (restrictChart tb (canonicalSlab H G)) d s k γ lam z C V T → T=S z) ∧
      let Y:=(exterior x ax).propagated γ lam (spectralJet S x s τ)
      ∀κ : ℂ,AnalyticAt ℂ (terminal (angularTrace Y)) z₀ ∧ AnalyticAt ℂ (terminal (slopeTrace Y)) z₀ ∧
        AnalyticAt ℂ (terminal (valueTrace Y)) z₀ ∧
        AnalyticAt ℂ (fun z=>κ*terminal (slopeTrace Y) z-terminal (valueTrace Y) z) z₀ := by
  obtain ⟨G,t,rt,tb,A⟩:=from_true_horizon_limits H rb (γ:=γ) lp hz
  let a:=(R+t)/2
  have h:R<a:=by dsimp [a];linarith
  have l:a<t:=by dsimp [a];linarith
  let x:Domain R t:=⟨a,h.le,l.le⟩
  refine ⟨G,t,rt,tb,x,h,?_⟩;intro C V
  obtain ⟨S,j,e⟩:=A C V
  exact ⟨S,j,e,fun κ=>source_of_seed (τ:=τ) x j (exterior x h) F γ lam κ⟩

#print axioms source_of_seed
#print axioms from_simple_horizon_through_infinity
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
