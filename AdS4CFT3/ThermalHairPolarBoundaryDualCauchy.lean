import AdS4CFT3.ThermalHairPolarBoundarySeparation
import AdS4CFT3.ThermalHairPolarSpectralOnShellBoundary

/-!
# Opposite-frequency UV witnesses need only ordinary constrained Cauchy existence

No pre-existing scattering matrix, Green function, or dual UV observations
are postulated. Initialize the spectral evolution by a constant analytic
jet at the one ordinary radius. The real geometric rates produce the
physical h,j and both BF coefficients for each opposite-frequency test
wave. This strips the boundary assumptions from the dual-completeness
condition of the separating ADM observable theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Canonical
open scoped Topology

def CauchyAt (R a : ℝ) (D S Z P B M : ℝ→ℂ) (γ lam z : ℂ) :=
  ∀v : Cell,diagonal a (D a) (S a) (Z a) (P a) (B a) γ lam z v=0 →
    ∃w : ℝ→Cell,w a=v ∧ OnShell R D S Z P B M γ lam z w

theorem RealExterior.physical_dual {R a g γ lam μ : ℝ} {d s Z φ p : ℝ→ℝ}
    (H : RealExterior a d s Z φ p g) (ra : R<a)
    (D : ArealDensity a γ d s Z p) (F : GeometricRates d s Z φ p) {z : ℂ} (mp : 0<μ)
    (cauchy : CauchyAt R a (reField d) (reField s) (reField Z) (reField p)
      (reField (fun r=>quarticPrime g (φ r))) (reField (fun r=>quarticHessian g (φ r))) γ lam (-z)) :
    ExteriorDual R a (reField d) (reField s) (reField Z) (reField p)
      (reField (fun r=>quarticPrime g (φ r))) (reField (fun r=>quarticHessian g (φ r)))
      (fun r : ℝ=>(Real.log (r/μ):ℂ)) (fun r : ℝ=>((r^(3/2:ℝ):ℝ):ℂ)) γ lam z := by
  intro v diag
  obtain ⟨y,matching,E⟩:=cauchy v diag
  let q:=fun _ : ℂ=>v
  have j:AnalyticAt ℂ q (-z):=analyticAt_const
  obtain ⟨m,B,t⟩:=H.boundaries_at_center ra D F j matching E mp
  exact ⟨y,matching,E,_,_,_,_,_,m,B,t⟩

#print axioms RealExterior.physical_dual
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
