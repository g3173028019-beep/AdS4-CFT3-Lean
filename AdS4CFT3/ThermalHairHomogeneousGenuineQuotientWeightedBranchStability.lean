import AdS4CFT3.ThermalHairHomogeneousGenuineQuotientPhysicalWeights
import AdS4CFT3.ThermalHairHomogeneousCompactWeightedSmallHairStability

/-! # Continuous quotient-profile branch has a genuine near-bald homogeneous stability region

The original free-radius construction supplies normalized compact
Banach factors H,A,N, exact scalar/gradient/mass formulas, and
the logarithmic BF reference. These inputs imply the actual
uniform weighted smallness needed by the true exterior potential
and no-growth theorem. The smallness is not assumed at the
physical areal level. The remaining physical sign condition is
nonnegative canonical fixed-entropy scalar curvature.

The historical named qFreeState OLean closure is not imported.
Its C¹ normalized-factor setup and literal solved mass/field
identities are the explicit interfaces here; every actual member
with the necessary physical background endpoints is eligible.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_genuine_quotient_branch_homogeneous_stability
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ h lam μ κ vol G b β L:ℝ} (gp:0≤γ) (hp:0≤h) (Lp:0≤L) (vp:0<vol) (Gn:0<G)
    {R a:ℝ→ℝ} {y:ℝ→E}
    (r1:Tendsto R (𝓝 b) (𝓝 1)) (a0:Tendsto a (𝓝 b) (𝓝 0)) (Y:ContinuousAt y b)
    (LH LA LN:E→L[ℝ]QuotientWeightProfile)
    {red slope base baseD:ℝ→ℝ} {m χ φ:ℝ→ℝ→ℝ}
    (C:ContinuousOn red (Ioc (0:ℝ) 1))
    (BF:Tendsto (fun u=>red u+Real.log u/2) (𝓝[>](0:ℝ)) (𝓝 β))
    (slopeBound:∀u∈Ioc (0:ℝ) 1,|slope u|≤L)
    (baseEq:∀u∈Ioc (0:ℝ) 1,base u=u^(3/4:ℝ)*red u)
    (slopeEq:∀u∈Ioc (0:ℝ) 1,baseD u=slope u*base u/u)
    (branch:∀ᶠ s in 𝓝 b,GenuineQuotientWeightedBranchData γ R a y LH LA LN red slope base baseD m φ s):
    ∀ᶠ s in 𝓝 b,∀I:LegacyQuarticPhysicalInputs (R s) γ lam μ s h (legacyCompactChart R m) (legacyCompactChart R χ) (legacyCompactChart R φ),
      ∀J:LegacyQuarticCanonicalResponse I,
      0≤(J.staticMetric.realStateResponse J.J.k I.H.dH (γ*(R s)*I.H.pH^2) I.H.pH κ vol G).hαα→
      ∀z∈openLaplace,¬actualRegularHomogeneousRobinMode
        (legacyQuarticProblem (R s) γ lam μ s h (legacyCompactChart R m) (legacyCompactChart R χ) (legacyCompactChart R φ)) J.τ κ z:=by
  obtain ⟨δ,D,small⟩:=genuine_quotient_branch_weighted_envelope_vanishes gp Lp r1 a0 Y LH LA LN
    C BF slopeBound baseEq slopeEq branch
  have cont:Continuous (compactToPhysicalSmallHairEnvelope h):=by unfold compactToPhysicalSmallHairEnvelope;fun_prop
  have Δ:Tendsto (fun s=>compactToPhysicalSmallHairEnvelope h (δ s)) (𝓝 b) (𝓝 0):=by
    simpa [Function.comp_def,compactToPhysicalSmallHairEnvelope] using cont.continuousAt.tendsto.comp D
  have Δp:∀ᶠ s in 𝓝 b,0≤compactToPhysicalSmallHairEnvelope h (δ s):=
    small.mono fun _ e=>compact_small_hair_envelope_nonneg hp e.1
  have P:=homogeneous_small_hair_criterion_near_zero (γ:=γ) (h:=h) Δ Δp
  filter_upwards [small,P] with s S0 B
  intro I J curv
  exact actual_compact_original_weighted_small_hair_stability J hp S0.1 S0.2.1 S0.2.2.1
    (fun u U=>(S0.2.2.2 u U).1) (fun u U=>(S0.2.2.2 u U).2.1)
    (fun u U=>(S0.2.2.2 u U).2.2.1) (fun u U=>(S0.2.2.2 u U).2.2.2)
    B.2.1 B.2.2 κ vol G vp Gn curv

#print axioms actual_genuine_quotient_branch_homogeneous_stability
end AdS4CFT3.Scalar.Thermal.Homogeneous
