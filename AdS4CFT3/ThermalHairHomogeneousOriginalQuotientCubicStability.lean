import AdS4CFT3.ThermalHairHomogeneousGenuineQuotientPhysicalWeights
import AdS4CFT3.ThermalHairHomogeneousActualFreeQuotientCubicStability

/-! # Original free-quotient source-free small-hair homogeneous stability closure

The actual original compact quotient mass, scalar and gradient
identities, continuous normalized Banach factors, and fixed
BF reference bounds yield the required physical weighted
smallness. The measured actual fixed-radius cubic source
curve and positive leading quartic overlap independently yield
positive canonical fixed-entropy curvature. Together these
two pieces exclude every true regular homogeneous positive-
Laplace Robin mode for sufficiently small nonzero source-free
hair. This conclusion does not separately presume either a
positive physical deformed potential or positive state scalar
curvature or Dirichlet freedom.

The explicit historical named Banach/profile and source trace
interfaces must be realized by the genuine branch; this theorem
does not assert their old dependency closure has been rebuilt.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_original_genuine_quotient_source_free_homogeneous_stability
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ lam μ h κ vol G b β L c₀ B₄ Lshape:ℝ}
    (g0:0<γ) (hp:0≤h) (vp:0<vol) (gp:0<G) (Lp:0≤L) (Bp:0<B₄)
    {P:(ℝ×ℝ)→ℝ} (PD:ContDiffAt ℝ 1 P (0,c₀))
    (leading:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*Lshape)
    {R a c χref:ℝ→ℝ} {y:ℝ→E}
    (r1:Tendsto R (𝓝 b) (𝓝 1)) (a0:Tendsto a (𝓝 b) (𝓝 0)) (c0:Tendsto c (𝓝 b) (𝓝 c₀))
    (Y:ContinuousAt y b)
    (LH LA LN:E→L[ℝ]QuotientWeightProfile)
    {red slope base baseD:ℝ→ℝ} {m χ φ:ℝ→ℝ→ℝ}
    (C:ContinuousOn red (Ioc (0:ℝ) 1))
    (BF:Tendsto (fun u=>red u+Real.log u/2) (𝓝[>](0:ℝ)) (𝓝 β))
    (slopeBound:∀u∈Ioc (0:ℝ) 1,|slope u|≤L)
    (baseEq:∀u∈Ioc (0:ℝ) 1,base u=u^(3/4:ℝ)*red u)
    (slopeEq:∀u∈Ioc (0:ℝ) 1,baseD u=slope u*base u/u)
    (branch:∀ᶠ s in 𝓝 b,GenuineQuotientWeightedBranchData γ R a y LH LA LN red slope base baseD m φ s):
    ∀ᶠ s in 𝓝 b,a s≠0→
      ∀I:LegacyQuarticPhysicalInputs (R s) γ lam μ s h (legacyCompactChart R m) (legacyCompactChart R χ) (legacyCompactChart R φ),
      ∀J:LegacyQuarticCanonicalResponse I,
      ∀U:PhysicalHorizonResponseCurve
        (J.staticMetric.realStateResponse J.J.k I.H.dH (γ*R s*I.H.pH^2) I.H.pH κ vol G)
        I.H.pH (J.J.k*R s/2) (I.H.φH,R s) (vol*(R s)^2/(4*G),I.α),
      κ=χref s+(a s)^2*P ((a s)^2,c s)→
      U.t=a s→U.tangent.2=0→
      (∀ᶠ t in 𝓝 U.t,(U.state t).2=R s*Real.sqrt (R s)*t)→
      (∀ᶠ t in 𝓝 U.t,(U.source t).2=freeQuotientFixedRadiusMixedSource P (χref s) κ (R s) (a s) (c s) t)→
      ∀z∈openLaplace,¬actualRegularHomogeneousRobinMode
        (legacyQuarticProblem (R s) γ lam μ s h (legacyCompactChart R m) (legacyCompactChart R χ) (legacyCompactChart R φ)) J.τ κ z:=by
  obtain ⟨δ,D,small⟩:=genuine_quotient_branch_physical_weighted_smallness g0.le hp Lp r1 a0 Y LH LA LN
    C BF slopeBound baseEq slopeEq branch
  exact actual_free_quotient_source_free_small_hair_no_homogeneous_growth hp vp gp Bp PD leading a0 c0 D small

#print axioms actual_original_genuine_quotient_source_free_homogeneous_stability
end AdS4CFT3.Scalar.Thermal.Homogeneous
