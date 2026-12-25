import AdS4CFT3.ThermalHairHomogeneousLegacyWeakOriginalEnergyJet
import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalBFParameterJets

/-! # Strong BF boundary readouts with ordinary first-order areal derivatives

The original physical BF normal contains the *ordinary radial
derivative* of the scalar. This definition remains valid even
when the full chart has no joint Fréchet second derivative.
The genuine mixed first jet gives its ordinary parameter
derivative and exactly matches the canonical optical normal.
The base normal is the actual background optical normal as
well. Only the actual physical geometry is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def legacyWeakBFNormal (φ:QBFArealChart→ℝ) (t r:ℝ):ℂ:=
  dynBFWeight r*((3/2:ℂ)*(φ (t,r):ℂ)+(r:ℂ)*((deriv (qBFFamilySlice φ t) r:ℝ):ℂ))

theorem legacy_weak_BF_normal_eq_original
    {φ:QBFArealChart→ℝ} {t r:ℝ} (H:DifferentiableAt ℝ φ (t,r)):
    legacyWeakBFNormal φ t r=legacyOriginalBFNormal φ t r:=by
  unfold legacyWeakBFNormal legacyOriginalBFNormal
  rw [(qBFrad_slice_jet H).deriv]

theorem LegacyUniformArealEquilibria.actual_weak_BF_readouts
    {R γ lam μ t h:ℝ} {m χ φ p:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) m χ φ p)
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
    {r:ℝ} (hr:R<r):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    let v:=realLift (qBFFamilySlice φ t)
    let w:=realLift (legacyUniformVariation φ t)
    homogeneousBFValue (masterField v) r=legacyOriginalBFValue φ t r∧
    homogeneousBFNormal P.s (masterField v) (masterOpticalNormal (realLift P.s) v (realLift P.p)) r=
      legacyWeakBFNormal φ t r∧
    HasDerivAt (fun s=>legacyOriginalBFValue φ s r) (homogeneousBFValue (masterField w) r) t∧
    HasDerivAt (fun s=>legacyWeakBFNormal φ s r)
      (homogeneousBFNormal P.s (masterField w) (masterOpticalNormal (realLift P.s) w (deriv w)) r) t:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let v:=realLift (qBFFamilySlice φ t)
  let w:=realLift (legacyUniformVariation φ t)
  have sn:P.s r≠0:=(mul_pos (Real.exp_pos _) (I.blackPos r hr)).ne'
  obtain ⟨x,n⟩:=actual_homogeneous_BF_readout (A.radius.trans hr) sn v (realLift P.p)
  obtain ⟨x',n'⟩:=actual_homogeneous_BF_readout (A.radius.trans hr) sn w (deriv w)
  dsimp only
  rw [x,n,x',n']
  have W:HasDerivAt (fun s=>(φ (s,r):ℂ)) (legacyUniformVariation φ t r:ℂ) t:=
    (A.scalarJet.parameter_jet hr).ofReal_comp
  have G:HasDerivAt (fun s=>((deriv (qBFFamilySlice φ s) r:ℝ):ℂ))
      ((deriv (legacyUniformVariation φ t) r:ℝ):ℂ) t:=(A.scalarJet.mixed_radial_parameter_jet hr).2.ofReal_comp
  have Gw:deriv w r=((deriv (legacyUniformVariation φ t) r:ℝ):ℂ):=
    ((A.scalarJet.mixed_radial_parameter_jet hr).1.hasDerivAt.ofReal_comp).deriv
  rw [Gw]
  exact ⟨rfl,rfl,W.const_mul (dynBFWeight r),
    ((W.const_mul (3/2:ℂ)).fun_add (G.const_mul (r:ℂ))).const_mul (dynBFWeight r)⟩

#print axioms LegacyUniformArealEquilibria.actual_weak_BF_readouts
end AdS4CFT3.Scalar.Thermal.Homogeneous
