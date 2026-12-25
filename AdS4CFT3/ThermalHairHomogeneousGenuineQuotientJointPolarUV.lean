import AdS4CFT3.ThermalHairHomogeneousGenuineQuotientPhysicalWeights
import AdS4CFT3.ThermalHairHomogeneousGenuineQuotientPolarWeightedProfiles
import AdS4CFT3.ThermalHairHomogeneousQuotientPolarPhysicalWeightReadout
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingJointUV

/-! # From the genuine compact quotient profiles to the actual quartic family joint UV

Both the ordinary compact weighted envelope (mass and
physical gradient) and the stronger scalar/gradient weights
come from the same actual original normalized H,A,N family.
The literal compact-to-areal pullback and original on-shell
Einstein lapse equation yield the genuine joint physical
UV rates needed for the finite-hair polar potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

theorem genuine_quotient_actual_quartic_weighted_envelope
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ h b β L:ℝ} (gp:0≤γ) (hp:0≤h) (Lp:0≤L)
    {R a:ℝ→ℝ} {y:ℝ→E}
    (r1:Tendsto R (𝓝 b) (𝓝 1)) (a0:Tendsto a (𝓝 b) (𝓝 0)) (Y:ContinuousAt y b)
    (LH LA LN:E→L[ℝ]QuotientWeightProfile)
    {red slope base baseD:ℝ→ℝ} {m φ:ℝ→ℝ→ℝ} {χ mom:QBFArealChart→ℝ}
    (C:ContinuousOn red (Ioc (0:ℝ) 1))
    (BF:Tendsto (fun u=>red u+Real.log u/2) (𝓝[>](0:ℝ)) (𝓝 β))
    (slopeBound:∀u∈Ioc (0:ℝ) 1,|slope u|≤L)
    (baseEq:∀u∈Ioc (0:ℝ) 1,base u=u^(3/4:ℝ)*red u)
    (slopeEq:∀u∈Ioc (0:ℝ) 1,baseD u=slope u*base u/u)
    (branch:∀ᶠ s in 𝓝 b,GenuineQuotientWeightedBranchData γ R a y LH LA LN red slope base baseD m φ s)
    (onShell:∀ᶠ s in 𝓝 b,QBFArealEquilibria (R s) γ s (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) (legacyCompactChart R m) χ (legacyCompactChart R φ) mom)
    (lapse:∀ᶠ s in 𝓝 b,Tendsto (qBFMetricLapse χ s) atTop (𝓝 1)):
    ∃Δ:ℝ→ℝ,Tendsto Δ (𝓝 b) (𝓝 0)∧∀ᶠ s in 𝓝 b,
      ActualQuarticWeightedEnvelope R γ h (legacyCompactChart R m) χ (legacyCompactChart R φ) mom s (Δ s):=by
  obtain ⟨δ,D,A⟩:=genuine_quotient_branch_physical_weighted_smallness gp hp Lp r1 a0 Y LH LA LN C BF
    slopeBound baseEq slopeEq branch
  obtain ⟨ε,F,B⟩:=genuine_quotient_polar_raw_weight_envelope_vanishes Lp r1 a0 Y LH LA LN C BF
    slopeBound baseEq slopeEq branch
  let K:ℝ:=(2:ℝ)^(11/8:ℝ)*(9/4+h+2)
  have Kp:0≤K:=by dsimp [K];positivity
  let Δ:=fun s=>δ s+K*ε s
  have Δ0:Tendsto Δ (𝓝 b) (𝓝 0):=by
    simpa [Δ] using D.add (F.const_mul K)
  refine ⟨Δ,Δ0,?_⟩
  have low:∀ᶠ s in 𝓝 b,ε s<1:=F.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [A,B,onShell,lapse,low] with s ⟨δp,HA⟩ ⟨εp,RL,RH,HB⟩ S U ep
  have eA:δ s≤Δ s:=by dsimp [Δ];linarith [mul_nonneg Kp εp]
  have eB:K*ε s≤Δ s:=by dsimp [Δ];linarith
  have W:=compact_polar_physical_uniform_weights hp εp ep.le RL RH
    (fun u U=>(HB u U).1) (fun u U=>(HB u U).2.1) (fun u U=>(HB u U).2.2)
  refine ⟨S,U,?_,?_,?_,?_,?_⟩
  · intro r hr
    exact (HA r hr).1.trans eA
  · intro r hr
    exact (HA r hr).2.2.1.trans eA
  · intro r hr
    exact (W r hr).1.trans eB
  · intro r hr
    exact (W r hr).2.1.trans eB
  · intro r hr
    exact (W r hr).2.2.trans eB

theorem genuine_quotient_original_quartic_joint_UV
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ h b β L lam μ:ℝ} (gp:0≤γ) (hp:0≤h) (Lp:0≤L)
    {R a:ℝ→ℝ} {y:ℝ→E}
    (r1:Tendsto R (𝓝 b) (𝓝 1)) (a0:Tendsto a (𝓝 b) (𝓝 0)) (Y:ContinuousAt y b)
    (LH LA LN:E→L[ℝ]QuotientWeightProfile)
    {red slope base baseD:ℝ→ℝ} {m φ:ℝ→ℝ→ℝ} {χ mom:QBFArealChart→ℝ}
    (C:ContinuousOn red (Ioc (0:ℝ) 1))
    (BF:Tendsto (fun u=>red u+Real.log u/2) (𝓝[>](0:ℝ)) (𝓝 β))
    (slopeBound:∀u∈Ioc (0:ℝ) 1,|slope u|≤L)
    (baseEq:∀u∈Ioc (0:ℝ) 1,base u=u^(3/4:ℝ)*red u)
    (slopeEq:∀u∈Ioc (0:ℝ) 1,baseD u=slope u*base u/u)
    (branch:∀ᶠ s in 𝓝 b,GenuineQuotientWeightedBranchData γ R a y LH LA LN red slope base baseD m φ s)
    (onShell:∀ᶠ s in 𝓝 b,QBFArealEquilibria (R s) γ s (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) (legacyCompactChart R m) χ (legacyCompactChart R φ) mom)
    (lapse:∀ᶠ s in 𝓝 b,Tendsto (qBFMetricLapse χ s) atTop (𝓝 1)):
    MovingQuarticJointUV b (movingLegacyQuartic R γ lam μ h (legacyCompactChart R m) χ (legacyCompactChart R φ)) (max 3 (3*h)):=by
  obtain ⟨Δ,U,Data⟩:=genuine_quotient_actual_quartic_weighted_envelope gp hp Lp r1 a0 Y LH LA LN C BF
    slopeBound baseEq slopeEq branch onShell lapse
  have r0:R b=1:=tendsto_nhds_unique ((tendsto_pure_pure R b).mono_right (pure_le_nhds _))
    (r1.mono_left (pure_le_nhds b))
  have Rc:ContinuousAt R b:=by
    change Tendsto R (𝓝 b) (𝓝 (R b))
    rw [r0]
    exact r1
  exact original_quartic_moving_UV_from_envelope gp hp Rc U Data

#print axioms genuine_quotient_actual_quartic_weighted_envelope
#print axioms genuine_quotient_original_quartic_joint_UV
end AdS4CFT3.Scalar.Thermal.Homogeneous

