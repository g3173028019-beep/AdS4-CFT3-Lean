import AdS4CFT3.ThermalHairHomogeneousStaticCutoffEnergy
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPhysicalInputs
import AdS4CFT3.ThermalHairHomogeneousBackgroundBFSqrtReal

/-! # The original real areal family cutoff energy equals the actual complex cutoff functional

The original mass m and real scalar φ define the literal finite
renormalized cutoff energy m/γ+(3/4−1/(2L))X². Its complex lift
is exactly the physical areal blackening cutoff expression with
F=r²−1−2m/r, at positive areal radius. The original ordinary
parameter derivatives are the same real Jacobi mass and scalar
already used by the actual canonical metric response. Thus the
actual cutoff energy derivative can be taken directly in the
original real QBFArealEquilibria chart, without constructing
a separate complex nonlinear family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

def legacyOriginalRealEnergyCutoff (μ γ:ℝ) (m φ:QBFArealChart→ℝ) (t r:ℝ):ℝ:=
  m (t,r)/γ+(3/4-1/(2*Real.log (r/μ)))*(scaledValue (qBFFamilySlice φ t) r)^2

def legacyOriginalComplexEnergyCutoff (μ γ:ℝ) (m φ:QBFArealChart→ℝ) (t r:ℝ):ℂ:=
  actualStaticCutoffEnergy μ γ r (qBFMetricBlack m t r:ℂ) (φ (t,r):ℂ)

theorem legacy_original_energy_cutoff_real_eq (μ γ t:ℝ) {r:ℝ} (rp:0<r)
    (m φ:QBFArealChart→ℝ):
    legacyOriginalComplexEnergyCutoff μ γ m φ t r=(legacyOriginalRealEnergyCutoff μ γ m φ t r:ℂ):=by
  have M:actualArealMassAt r (qBFMetricBlack m t r:ℂ)=(m (t,r):ℂ):=by
    unfold actualArealMassAt qBFMetricBlack
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr rp.ne'] <;> ring
  have X:dynBFWeight r*(φ (t,r):ℂ)=(scaledValue (qBFFamilySlice φ t) r:ℂ):=by
    rw [←background_BF_sqrt_value_eq rp (qBFFamilySlice φ t)]
    unfold backgroundBFValue backgroundBFWeight dynBFWeight qBFFamilySlice
    push_cast
    rfl
  unfold legacyOriginalComplexEnergyCutoff legacyOriginalRealEnergyCutoff actualStaticCutoffEnergy
  rw [M,X]
  unfold dynBFLog
  push_cast
  rfl

theorem legacy_original_energy_cutoff_parameter_jet
    {R γ lam μ t h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    {r:ℝ} (hr:R<r):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    HasDerivAt (fun s=>legacyOriginalComplexEnergyCutoff μ γ m φ s r)
      (actualStaticCutoffEnergyVariation P (realLift (qBFFamilySlice φ t))
        (fun r:ℝ=> -2*(qBFParamPartial m t r:ℂ)/(r:ℂ)) (realLift (qBFParamPartial φ t)) r) t:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  have F:HasDerivAt (fun s=>(qBFMetricBlack m s r:ℂ)) (-2*(qBFParamPartial m t r:ℂ)/(r:ℂ)) t:=by
    apply (qBFMetricBlack_param ((A.massSmooth r hr).differentiableAt (by norm_num))).ofReal_comp.congr_deriv
    push_cast
    ring
  have V:HasDerivAt (fun s=>(φ (s,r):ℂ)) (qBFParamPartial φ t r:ℂ) t:=
    (qBFparam_slice_jet ((A.scalarSmooth r hr).differentiableAt (by norm_num))).ofReal_comp
  exact actual_static_cutoff_energy_tangent μ γ r F V

#print axioms legacy_original_energy_cutoff_real_eq
#print axioms legacy_original_energy_cutoff_parameter_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
