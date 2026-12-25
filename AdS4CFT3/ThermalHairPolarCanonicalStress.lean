import AdS4CFT3.ThermalHairPolarObservablePlane

/-!
# Matching the archive's Brown--York stress sign and source normalization

The existing Renyi.BY energy and pressure use the mixed stress
T=K trace·1−K−2·1+G on the cutoff (outward K=+½£ₙq).
Consequently the physical trace-free stress is the *negative* of the
outward extrinsic-minus-curvature observation. Stating both convention
and coefficient removes an otherwise real sign ambiguity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Ingoing Real
open scoped Topology

def canonicalAngular (D S : ℝ→ℝ) (z : ℂ) (H ξ t L : ℝ→ℂ) (r : ℝ) :=
  (r:ℂ)^3*(curvatureStress D S z (boundaryTime D S z H ξ t) (boundaryMixed D S z t L) (boundaryShape L) r-
    extrinsicStress D S (boundaryShape L) r)

theorem canonical_sign (D S : ℝ→ℝ) (z : ℂ) (H ξ t L : ℝ→ℂ) (r : ℝ) :
    canonicalAngular D S z H ξ t L r= -cutoffStress D S z H ξ t L (-1) r := by
  unfold canonicalAngular cutoffStress;ring

theorem CutoffResponse.canonical {R lam : ℝ} {D S φ : ℝ→ℝ} {z m h α β : ℂ} {w : ℝ→Vec}
    (M : CutoffResponse R lam D S φ z w m h α β) :
    ∃ ξ t L : ℝ→ℂ,RadialGauge R D S (fun r=>w r 0) ξ h ∧ SurfaceGauge R D S z m h ξ (fun r=>w r 1) t L ∧
    Tendsto (canonicalAngular D S z (fun r=>w r 0) ξ t L) atTop (𝓝 (h/2)) ∧
    (∀ μ : ℝ,0<μ → StrongBF μ (gaugeMatterField φ ξ (fun r=>w r 3)) α (β+(log μ:ℂ)*α)) := by
  obtain ⟨ξ,t,L,X,G,_,F,Q⟩:=M.fields
  refine ⟨ξ,t,L,X,G,?_,F⟩
  apply (show Tendsto (fun r=> -cutoffStress D S z (fun u=>w u 0) ξ t L (-1) r) atTop (𝓝 (h/2)) by
    simpa only [neg_div,neg_neg] using (Q (-1)).neg).congr'
  filter_upwards with r using (canonical_sign ..).symm

theorem ObservedPlane.canonical_response {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z h₀ h₁ b₀ b₁ : ℂ}
    {u v : ℝ→Vec} {P : SourceMatrix} (M : ObservedPlane g γ R lam D S φ τ z u v P h₀ h₁ b₀ b₁)
    (d : P.det≠0) (m α : ℂ) :
    let w:=superpose (P.sizeAt m α) (P.matterAt m α) u v
    ∃ ξ t L : ℝ→ℂ,
      Tendsto (canonicalAngular D S z (fun r=>w r 0) ξ t L) atTop (𝓝 (sourceReadout P h₀ h₁ m α/2)) ∧
      StrongBF 1 (gaugeMatterField φ ξ (fun r=>w r 3)) α (sourceReadout P b₀ b₁ m α) ∧
      SliceEquations g γ R lam D S φ z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3) := by
  obtain ⟨O,W⟩:=M.response d m α
  obtain ⟨ξ,t,L,_,_,T,B⟩:=O.canonical
  refine ⟨ξ,t,L,T,?_,W⟩
  simpa only [Real.log_one,Complex.ofReal_zero,zero_mul,add_zero] using B 1 zero_lt_one

#print axioms ObservedPlane.canonical_response
end AdS4CFT3.Scalar.Thermal.Polar.UV
