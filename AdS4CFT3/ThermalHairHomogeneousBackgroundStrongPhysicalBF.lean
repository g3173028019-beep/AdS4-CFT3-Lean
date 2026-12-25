import AdS4CFT3.ThermalHairHomogeneousBackgroundStrongRealBF
import AdS4CFT3.ThermalHairHomogeneousBackgroundBFSqrtReadout

/-! # The same original real background supplies the strong physical optical BF pair

Convert the just-derived real trace to the physical complex optical
readouts used by the actual full static cutoff differential. The
nonlinear background itself is not treated as a linearized solution;
only its scalar value and true first radial normal are identified.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem LegacyQuarticPhysicalInputs.actual_background_strong_physical_BF
    {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    let v:=realLift (qBFFamilySlice φ t)
    HomogeneousBFTrace P.mu P.s (masterField v) (masterOpticalNormal (realLift P.s) v (realLift P.p)) I.α I.β:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let φ0:=qBFFamilySlice φ t
  obtain ⟨X,N⟩:=I.actual_background_strong_real_BF A
  have Xc:=Complex.continuous_ofReal.continuousAt.tendsto.comp X
  have Nc:=Complex.continuous_ofReal.continuousAt.tendsto.comp N
  constructor
  · apply Xc.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    obtain ⟨Xr,_⟩:=actual_background_BF_optical_readouts (A.radius.trans hr)
      ((I.ends A).horizon.speed r hr).ne' φ0 P.p
    rw [Xr]
    unfold dynBFLog
    change ((backgroundBFValue φ0 r-I.α*Real.log (r/μ):ℝ):ℂ)=_
    push_cast
    change _=(backgroundBFValue φ0 r:ℂ)-(Real.log (r/μ):ℂ)*(I.α:ℂ)
    ring
  · simp only [Complex.ofReal_zero] at Nc
    apply Nc.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    obtain ⟨_,Nr⟩:=actual_background_BF_optical_readouts (A.radius.trans hr)
      ((I.ends A).horizon.speed r hr).ne' φ0 P.p
    rw [Nr]
    unfold dynBFLog
    change ((Real.log (r/μ)*(backgroundBFNormal φ0 P.p r-I.α):ℝ):ℂ)=_
    push_cast <;> rfl

#print axioms LegacyQuarticPhysicalInputs.actual_background_strong_physical_BF
end AdS4CFT3.Scalar.Thermal.Homogeneous
