import AdS4CFT3.ThermalHairPolarUVStressProjection
import AdS4CFT3.ThermalHairPolarUVGaugeMatter
import AdS4CFT3.ThermalHairPolarSpectralCondition

/-!
# Concrete finite-hair polar angular stress and BF data at conformal infinity

The anisotropic mixed spatial stress is the coefficient of the trace-free
Hessian of the compact harmonic. In the outward K=+½£ₙq convention and
before the overall gravitational coupling, its limit is −H₁/2. The
scalar source and response survive the gauge change, including normal
logarithms. This is an actual component of the response, not by itself
every component of the boundary stress tensor.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Real
open scoped Topology

def cutoffStress (D S : ℝ→ℝ) (z : ℂ) (H ξ t L : ℝ→ℂ) (σ : ℂ) (r : ℝ) := (r:ℂ)^3*
  (extrinsicStress D S (boundaryShape L) r+σ*curvatureStress D S z (boundaryTime D S z H ξ t)
    (boundaryMixed D S z t L) (boundaryShape L) r)

structure CutoffResponse (R lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (w : ℝ→Vec) (m h α β : ℂ) : Prop where
  metrics : MetricNormals w z m h
  initialBF : ∀ μ : ℝ,0<μ → BoundaryData μ w m α (β+(log μ:ℂ)*α)
  fields : ∃ ξ t L : ℝ→ℂ,
    RadialGauge R D S (fun r=>w r 0) ξ h ∧ SurfaceGauge R D S z m h ξ (fun r=>w r 1) t L ∧
    InducedNormals z m h (boundaryTime D S z (fun r=>w r 0) ξ t) (boundaryMixed D S z t L)
      (boundarySize lam (fun r=>w r 2) ξ L) (boundaryShape L) ∧
    (∀ μ : ℝ,0<μ → StrongBF μ (gaugeMatterField φ ξ (fun r=>w r 3)) α (β+(log μ:ℂ)*α)) ∧
    (∀ σ : ℂ,Tendsto (cutoffStress D S z (fun r=>w r 0) ξ t L σ) atTop (𝓝 (-h/2)))

theorem full_cutoff_readout {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) (Z : ∀r,R<r → 0<qOrbitSlope D S r) (P : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r)
    {z : ℂ} {w : ℝ→Vec} (W : ∀r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) :
    ∃ m h α β : ℂ,CutoffResponse R lam D S φ z w m h α β := by
  obtain ⟨m,h,M⟩:=first_metric_readout A F Z W
  obtain ⟨n,α,β,V⟩:=full_boundary_data A F Z W
  have mn:=tendsto_nhds_unique M.angular (V 1 zero_lt_one).angular
  subst n
  let H:=fun r=>w r 0;let J:=fun r=>w r 1
  let ξ:=radialShift R D S H
  let t:=anchoredPrimitive R (timeDrive S z ξ J);let L:=anchoredPrimitive R (angleDrive D S ξ)
  have smooth (i : Fin 5) (r : ℝ) (e : R<r) :=(hasDerivAt_pi.mp (W r e) i).differentiableAt
  have X:RadialGauge R D S H ξ h:=solve_radial_gauge A F (fun r e=>(smooth 0 r e).continuousAt.continuousWithinAt) M.time
  have G:SurfaceGauge R D S z m h ξ J t L:=solve_surface_gauge A F X (fun r e=>(smooth 1 r e).continuousAt.continuousWithinAt) M.mixed
  have N:=induced_normals (lam:=lam) A F M X G
  refine ⟨m,h,α,β,M,V,ξ,t,L,X,G,N,?_,?_⟩
  · intro μ p;exact StrongBF.gauge_invariant A F P X p (V μ p).scalar (smooth 3)
  · intro σ;exact subtracted_shear_limit A F X G N σ

theorem CutoffResponse.unique {R lam : ℝ} {D S φ : ℝ→ℝ} {z : ℂ} {w : ℝ→Vec} {m h α β m' h' α' β' : ℂ}
    (X : CutoffResponse R lam D S φ z w m h α β) (Y : CutoffResponse R lam D S φ z w m' h' α' β') :
    m=m' ∧ h=h' ∧ α=α' ∧ β=β' := by
  obtain ⟨q,a,b⟩:=(X.initialBF 1 zero_lt_one).unique zero_lt_one (Y.initialBF 1 zero_lt_one)
  simp only [Real.log_one,Complex.ofReal_zero,zero_mul,add_zero] at b
  exact ⟨q,tendsto_nhds_unique X.metrics.time Y.metrics.time,a,b⟩

end AdS4CFT3.Scalar.Thermal.Polar.UV

namespace AdS4CFT3.Scalar.Thermal
open Filter Set Polar Polar.Ingoing Polar.UV Polar.Hamilton
open scoped Topology

theorem actual_ordered_polar_cutoff_response (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F;let Φ:=qThermalHessianPhi g γ a
    ∀ (lam : ℝ) (z : ℂ) (w : ℝ→Vec),
      (∀r,R<r → HasDerivAt w (dyn g γ lam D S Φ z r (w r)) r) →
        ∃ m h α β : ℂ,CutoffResponse R lam D S Φ z w m h α β := by
  filter_upwards [actual_ordered_polar_background g γ,actual_ordered_polar_UV_rates g γ,
    actual_ordered_positive_redshift g γ,qThermal_path g γ] with a A F Z path
  dsimp only;exact fun lam z w W=>full_cutoff_readout A F.2 (fun r e=>(Z r e).2) (fun r e=>path.2.self_of_nhds.scalar₂ r e) W

theorem actual_ordered_longitudinal_stress_from_horizon (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F;let Φ:=qThermalHessianPhi g γ a;let τ:=qArealTortoise R D F
    ∀ (lam : ℝ) (z : ℂ),0<lam → 0≤z.re → ∀ C V : ℂ,
      ∃ (w : ℝ→Vec) (m h α β : ℂ),GlobalSeed g γ R lam D S Φ τ z C V w ∧ CutoffResponse R lam D S Φ z w m h α β := by
  filter_upwards [actual_ordered_longitudinal_ingoing g γ,actual_ordered_polar_cutoff_response g γ] with a T B
  dsimp only;intro lam z p ez C V
  obtain ⟨w,K,_⟩:=T lam z p ez C V
  obtain ⟨m,h,α,β,Q⟩:=B lam z w K.radial
  exact ⟨w,m,h,α,β,K,Q⟩

#print axioms actual_ordered_polar_cutoff_response
#print axioms actual_ordered_longitudinal_stress_from_horizon
end AdS4CFT3.Scalar.Thermal
