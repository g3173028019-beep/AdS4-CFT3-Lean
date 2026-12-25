import AdS4CFT3.ThermalHairHomogeneousQuotientRawWeightedEnvelope
import AdS4CFT3.ThermalHairHomogeneousQuotientReferenceWeightedBounds
import AdS4CFT3.ThermalHairHomogeneousQuotientNormalizedProfileBounds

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

def quotientWeightProfileValue (P:QuotientWeightProfile) (u:ℝ):ℝ:=
  if U:u∈Icc (0:ℝ) 1 then P ⟨u,U⟩ else 0

theorem quotient_weight_profile_value_readout (P:QuotientWeightProfile) {u:ℝ} (U:u∈Icc (0:ℝ) 1):
    quotientWeightProfileValue P u=P ⟨u,U⟩:=by simp [quotientWeightProfileValue,U]

structure GenuineQuotientWeightedBranchData {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ:ℝ) (R a:ℝ→ℝ) (y:ℝ→E)
    (LH LA LN:E→L[ℝ]QuotientWeightProfile)
    (red slope base baseD:ℝ→ℝ) (m φ:ℝ→ℝ→ℝ) (s:ℝ):Prop where
  radial:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (φ s) u
  scalar:∀u∈Ioc (0:ℝ) 1,
    φ s u=a s*base u*quotientWeightProfileValue (quotientNormalizedH LH (a s) (y s)) u
  gradient:∀u∈Ioo (0:ℝ) 1,
    deriv (φ s) u=a s*baseD u*quotientWeightProfileValue (quotientNormalizedA LH LA (a s) (y s)) u
  mass:∀u∈Ioc (0:ℝ) 1,m s u=R s*((R s)^2-1)/2+(R s)^3*(1-u)*(a s)^2*
    ((a s)^2*quotientWeightProfileValue (LN (y s)) u-
      γ*(red u)^2*slope u*(quotientWeightProfileValue (quotientNormalizedH LH (a s) (y s)) u)^2)

theorem genuine_quotient_branch_weighted_envelope_vanishes
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ b β L:ℝ} (gp:0≤γ) (Lp:0≤L)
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
    ∃δ:ℝ→ℝ,Tendsto δ (𝓝 b) (𝓝 0)∧
      ∀ᶠ s in 𝓝 b,0≤δ s∧1/2≤R s∧R s≤2∧
        ∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (φ s) u∧
          |Real.sqrt u*m s u|≤δ s∧|φ s u/Real.sqrt u|≤δ s∧
          |Real.sqrt u*deriv (φ s) u|≤δ s:=by
  obtain ⟨KV,KD,KM,KVp,KDp,KMp,vBound,dBound,mBound⟩:=quotient_reference_three_weight_bounds Lp C BF slopeBound baseEq slopeEq
  have A:ContinuousAt a b:=by
    have z:a b=0:=tendsto_nhds_unique ((tendsto_pure_pure a b).mono_right (pure_le_nhds _)) (a0.mono_left (pure_le_nhds b))
    change Tendsto a (𝓝 b) (𝓝 (a b))
    rw [z]
    exact a0
  obtain ⟨KH,KA,KN,KH0,KA0,KN0,near⟩:=actual_continuous_quotient_profile_factors_uniform A Y LH LA LN
  let δ:=fun s=>quotientRawHairEnvelope γ (R s) (a s) KH KA KN KV KD KM
  refine ⟨δ,quotient_raw_hair_envelope_tends_zero r1 a0,?_⟩
  have rb₁:∀ᶠ s in 𝓝 b,(1/2:ℝ)<R s:=r1.eventually (Ioi_mem_nhds (by norm_num))
  have rb₂:∀ᶠ s in 𝓝 b,R s<(2:ℝ):=r1.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [branch,near,rb₁,rb₂] with s hs bound rlo rhi
  let H:=fun u=>quotientWeightProfileValue (quotientNormalizedH LH (a s) (y s)) u
  let A:=fun u=>quotientWeightProfileValue (quotientNormalizedA LH LA (a s) (y s)) u
  let N:=fun u=>quotientWeightProfileValue (LN (y s)) u
  have hb(u:ℝ)(U:u∈Ioc (0:ℝ) 1):|H u|≤KH∧|A u|≤KA∧|N u|≤KN:=by
    have eq: u∈Icc (0:ℝ) 1:=⟨U.1.le,U.2⟩
    simpa [H,A,N,quotient_weight_profile_value_readout _ eq] using bound ⟨u,eq⟩
  have B:=quotient_raw_weighted_hair_envelope gp (show 0<R s by linarith) KH0 KA0 KN0 KVp KDp KMp
    (fun u U=>(hb u U).1) (fun u U=>(hb u U).2.1) (fun u U=>(hb u U).2.2)
    vBound dBound mBound hs.scalar hs.gradient hs.mass
  exact ⟨B.1,rlo.le,rhi.le,fun u U=>⟨hs.radial u U,B.2 u U⟩⟩

#print axioms genuine_quotient_branch_weighted_envelope_vanishes
end AdS4CFT3.Scalar.Thermal.Homogeneous
