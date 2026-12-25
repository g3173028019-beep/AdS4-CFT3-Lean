import AdS4CFT3.ThermalHairHomogeneousQuotientPolarReferenceWeights
import AdS4CFT3.ThermalHairHomogeneousGenuineQuotientRawProfiles

/-! # Actual continuous original quotient family has stronger polar BF weights

The same literal normalized compact H/A factors of the
historical Banach branch used for the homogeneous no-growth
proof control the stronger u^{-11/16}φ and u^{5/16}φ_u
weights, uniformly on the entire actual compact exterior.
Their common bound tends to zero with raw amplitude.
These stronger rates are needed by the coupled polar
high-angle UV joint estimates, including the cubic mixing
terms; they are derived from the genuine logarithmic
reference rather than independently assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set
open scoped Topology

theorem genuine_quotient_polar_raw_weight_envelope_vanishes
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ b β L:ℝ} (Lp:0≤L)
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
          |φ s u/u^(11/16:ℝ)|≤δ s∧|u^(5/16:ℝ)*deriv (φ s) u|≤δ s:=by
  obtain ⟨K,Kp,vBound,dBound⟩:=quotient_reference_polar_weights Lp C BF slopeBound baseEq slopeEq
  have A:ContinuousAt a b:=by
    have z:a b=0:=tendsto_nhds_unique ((tendsto_pure_pure a b).mono_right (pure_le_nhds _))
      (a0.mono_left (pure_le_nhds b))
    change Tendsto a (𝓝 b) (𝓝 (a b))
    rw [z]
    exact a0
  obtain ⟨KH,KA,KN,KH0,KA0,KN0,near⟩:=actual_continuous_quotient_profile_factors_uniform A Y LH LA LN
  let D:=K*(KH+L*KA)
  have D0:0≤D:=by dsimp [D];positivity
  let δ:=fun s=>|a s| *D
  have t0:Tendsto δ (𝓝 b) (𝓝 0):=by simpa [δ] using a0.abs.mul_const D
  refine ⟨δ,t0,?_⟩
  have rb₁:∀ᶠ s in 𝓝 b,(1/2:ℝ)<R s:=r1.eventually (Ioi_mem_nhds (by norm_num))
  have rb₂:∀ᶠ s in 𝓝 b,R s<(2:ℝ):=r1.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [branch,near,rb₁,rb₂] with s hs bound rlo rhi
  refine ⟨mul_nonneg (abs_nonneg _) D0,rlo.le,rhi.le,?_⟩
  intro u U
  let e:QuotientWeightInterval:=⟨u,Ioo_subset_Icc_self U⟩
  let V:=quotientWeightProfileValue (quotientNormalizedH LH (a s) (y s)) u
  let A:=quotientWeightProfileValue (quotientNormalizedA LH LA (a s) (y s)) u
  have Vb:|V|≤KH:=by
    dsimp only [V]
    rw [quotient_weight_profile_value_readout _ e.2]
    exact (bound e).1
  have Ab:|A|≤KA:=by
    dsimp only [A]
    rw [quotient_weight_profile_value_readout _ e.2]
    exact (bound e).2.1
  have Ub:u∈Ioc (0:ℝ) 1:=⟨U.1,U.2.le⟩
  refine ⟨hs.radial u U,?_,?_⟩
  · rw [hs.scalar u Ub]
    change |a s*base u*V/u^(11/16:ℝ)|≤_
    rw [show a s*base u*V/u^(11/16:ℝ)=a s*(base u/u^(11/16:ℝ))*V by ring,abs_mul,abs_mul]
    calc |a s| *|base u/u^(11/16:ℝ)| *|V|≤|a s| *K*KH:=
      mul_le_mul (mul_le_mul_of_nonneg_left (vBound u Ub) (abs_nonneg _)) Vb (abs_nonneg _) (by positivity)
      _≤δ s:=by
        dsimp [δ,D]
        nlinarith only [mul_nonneg (abs_nonneg (a s)) (mul_nonneg Kp (mul_nonneg Lp KA0))]
  · rw [hs.gradient u U]
    change |u^(5/16:ℝ)*(a s*baseD u*A)|≤_
    rw [show u^(5/16:ℝ)*(a s*baseD u*A)=a s*(u^(5/16:ℝ)*baseD u)*A by ring,abs_mul,abs_mul]
    calc |a s| *|u^(5/16:ℝ)*baseD u| *|A|≤|a s| *(K*L)*KA:=
      mul_le_mul (mul_le_mul_of_nonneg_left (dBound u Ub) (abs_nonneg _)) Ab (abs_nonneg _) (by positivity)
      _≤δ s:=by
        dsimp [δ,D]
        nlinarith only [mul_nonneg (abs_nonneg (a s)) (mul_nonneg Kp KH0)]

#print axioms genuine_quotient_polar_raw_weight_envelope_vanishes
end AdS4CFT3.Scalar.Thermal.Homogeneous
