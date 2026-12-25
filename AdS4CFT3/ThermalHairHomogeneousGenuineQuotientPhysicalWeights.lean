import AdS4CFT3.ThermalHairHomogeneousGenuineQuotientRawProfiles
import AdS4CFT3.ThermalHairHomogeneousCompactPhysicalWeightReadout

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
open scoped Topology

theorem genuine_quotient_branch_physical_weighted_smallness
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ h b β L:ℝ} (gp:0≤γ) (hp:0≤h) (Lp:0≤L)
    {R a:ℝ→ℝ} {y:ℝ→E}
    (r1:Tendsto R (𝓝 b) (𝓝 1)) (a0:Tendsto a (𝓝 b) (𝓝 0)) (Y:ContinuousAt y b)
    (LH LA LN:E→L[ℝ]QuotientWeightProfile)
    {red slope base baseD:ℝ→ℝ} {m φ:ℝ→ℝ→ℝ}
    (C:ContinuousOn red (Ioc (0:ℝ) 1))
    (BF:Tendsto (fun u=>red u+Real.log u/2) (𝓝[>](0:ℝ)) (𝓝 β))
    (slopeBound:∀u∈Ioc (0:ℝ) 1,|slope u|≤L)
    (baseEq:∀u∈Ioc (0:ℝ) 1,base u=u^(3/4:ℝ)*red u)
    (slopeEq:∀u∈Ioc (0:ℝ) 1,baseD u=slope u*base u/u)
    (branch:∀ᶠ s in 𝓝 b,GenuineQuotientWeightedBranchData γ R a y LH LA LN red slope base baseD m φ s):
    ∃Δ:ℝ→ℝ,Tendsto Δ (𝓝 b) (𝓝 0)∧
      ∀ᶠ s in 𝓝 b,0≤Δ s∧∀r>R s,
        |(legacyCompactChart R m) (s,r)/r|≤Δ s∧
        |(legacyCompactChart R φ) (s,r)|≤Δ s∧
        |r^2*deriv (qBFFamilySlice (legacyCompactChart R φ) s) r|≤Δ s∧
        |r*qBFQuarticForce h ((legacyCompactChart R φ) (s,r))|≤Δ s:=by
  obtain ⟨δ,D,small⟩:=genuine_quotient_branch_weighted_envelope_vanishes gp Lp r1 a0 Y LH LA LN
    C BF slopeBound baseEq slopeEq branch
  have cont:Continuous (compactToPhysicalSmallHairEnvelope h):=by unfold compactToPhysicalSmallHairEnvelope;fun_prop
  have Δ:Tendsto (fun s=>compactToPhysicalSmallHairEnvelope h (δ s)) (𝓝 b) (𝓝 0):=by
    simpa [Function.comp_def,compactToPhysicalSmallHairEnvelope] using cont.continuousAt.tendsto.comp D
  refine ⟨fun s=>compactToPhysicalSmallHairEnvelope h (δ s),Δ,?_⟩
  filter_upwards [small] with s S0
  exact ⟨compact_small_hair_envelope_nonneg hp S0.1,compact_weighted_bounds_to_physical_small_hair hp S0.1 S0.2.1 S0.2.2.1
    (fun u U=>(S0.2.2.2 u U).1) (fun u U=>(S0.2.2.2 u U).2.1)
    (fun u U=>(S0.2.2.2 u U).2.2.1) (fun u U=>(S0.2.2.2 u U).2.2.2)⟩

#print axioms genuine_quotient_branch_physical_weighted_smallness
end AdS4CFT3.Scalar.Thermal.Homogeneous
