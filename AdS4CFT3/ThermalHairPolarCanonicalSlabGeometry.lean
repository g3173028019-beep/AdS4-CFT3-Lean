import AdS4CFT3.ThermalHairPolarTrueSeedLocalField
import AdS4CFT3.ThermalHairPolarOpticalEndFromRates

/-!
# From finite-hair horizon, areal Einstein equations, and KG to the physical slab

The two apparent extra requirements of the local perturbation chart,
its radial backreaction mixing and nonvanishing redshift, are outputs
of stationary background equations. The potential is the same quartic
used by both endpoint constructions. The matching time is an ordinary
tortoise primitive on the exterior, not an adjustable complex phase.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer ConstraintLift
open scoped Topology

theorem exterior_thermal_geometry {R k d₀ p₀ p₁ l B₀ U₀ γ : ℝ} {d s Z p b M : ℝ→ℝ}
    (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p b M) (D : ArealDensity R γ d s Z p)
    (B : Background R (reField d) (reField s) (reField Z) (reField p) (reField b)) :
    (∀r,R<r → 0<enthalpy Z s r) ∧ ∀r,R<r → 0<Z r :=by
  obtain ⟨h₀,hz⟩:=simple_thermal_limits H D
  have e:=enthalpy_from_horizon B H.gravity H.lapse h₀ hz
  refine ⟨e,?_⟩;intro r er
  have h:=e r er;dsimp [enthalpy] at h
  by_contra! n;nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) n,mul_pos (H.radius.trans er) (H.speed r er)]

theorem true_metric_mix {R γ g r : ℝ} {d s Z p φ : ℝ→ℝ} (D : ArealDensity R γ d s Z p)
    (B : Background R (reField d) (reField s) (reField Z) (reField p) (reField (fun x=>quarticPrime g (φ x))))
    (er : R<r) (φj : HasDerivAt φ (p r) r) :
    ((r^2*p r*(deriv d r/d r)-r^2*deriv p r-2*r*p r:ℝ):ℂ)=
      (r:ℂ)^2*((p r:ℂ)*(Z r:ℂ)-(d r:ℂ)*(quarticPrime g (φ r):ℂ))/(s r:ℂ) :=by
  have geo:=genuine_geometry D B er φj
  have pj:DifferentiableAt ℝ p r:=Complex.reCLM.differentiableAt.comp r geo.profile.differentiableAt
  have sj:HasDerivAt (reField s) ((deriv s r:ℝ):ℂ) r:=(D.speedJet r er).hasDerivAt.ofReal_comp
  have pp:HasDerivAt (reField p) ((deriv p r:ℝ):ℂ) r:=pj.hasDerivAt.ofReal_comp
  have j:=((((radJet r).derivative.fun_pow 2).fun_mul sj).fun_mul pp).unique (B.scalar r er)
  have eq:(2*(r:ℂ)*(s r:ℂ)+(r:ℂ)^2*((deriv s r:ℝ):ℂ))*(p r:ℂ)+(r:ℂ)^2*(s r:ℂ)*((deriv p r:ℝ):ℂ)=
      (r:ℂ)^2*(d r:ℂ)*(quarticPrime g (φ r):ℂ):=by
    dsimp only [radJet,reField] at j;linear_combination (norm:=ring) j
  rw [D.redshift r er];push_cast
  exact scalar_mix_from_background (ofReal_ne_zero.mpr (B.radius.trans er).ne') (ofReal_ne_zero.mpr (D.speed r er).ne') eq

theorem true_slab {R t b k d₀ p₀ p₁ l B₀ U₀ g γ : ℝ} {d s Z φ p τ : ℝ→ℝ}
    (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p (fun v=>quarticPrime g (φ v)) (fun v=>quarticHessian g (φ v)))
    (G : HorizonMetric R b k d s) (tb : t≤b) (D : ArealDensity R γ d s Z p)
    (B : Background R (reField d) (reField s) (reField Z) (reField p) (reField (fun x=>quarticPrime g (φ x))))
    (φj : ∀r,R<r → HasDerivAt φ (p r) r) (τj : ∀r,R<r → HasDerivAt τ (1/s r) r) :
    PhysicalSlab (restrictChart tb (canonicalSlab H G)) d s Z p (fun v=>quarticPrime g (φ v)) (fun v=>quarticHessian g (φ v)) τ γ :=by
  have E:=exterior_thermal_geometry H D B
  refine ⟨H.radius,fun r h=>(H.speed r h).ne',fun r h=>(E.2 r h).ne',?_,?_,?_,?_,τj,D.speedJet,D.redshift,
    fun r h=>genuine_geometry D B h (φj r h)⟩
  · intro x h;rw [D.redshift x h];exact true_shrunken_coeffs H G tb x h
  · intro x h;exact (true_exterior_coefficients H G (restrictPoint tb x) h).1
  · intro x h;exact (true_exterior_coefficients H G (restrictPoint tb x) h).2.2.2.2.2.2.2.1
  · intro x h;exact (true_exterior_coefficients H G (restrictPoint tb x) h).2.2.2.2.2.2.2.2.trans (true_metric_mix D B h (φj x h))

#print axioms true_metric_mix
#print axioms true_slab
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
