import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPhysicalHorizon
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPhysicalBackground

/-! # Physical endpoint inputs directly in the original quartic areal data

The old nonlinear equations are to be posed with finite horizon mass,
lapse and scalar jets, positive exterior blackening, positive surface
gravity, the true strong BF pair, normalized lapse and finite
renormalized energy. These data now construct, rather than assume,
the physical background and regular horizon packet used by the
actual fluctuation problem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

structure LegacyQuarticPhysicalInputs (R γ lam μ t h:ℝ) (m χ φ:QBFArealChart→ℝ) where
  H : LegacyQuarticHorizonData R γ t h m χ φ
  α : ℝ
  β : ℝ
  energy : ℝ
  γpos : 0<γ
  angularPos : 0<lam
  scalePos : 0<μ
  blackPos : ∀r>R,0<qBFMetricBlack m t r
  lapseUV : Tendsto (qBFMetricLapse χ t) atTop (𝓝 1)
  valueBF : Tendsto (fun r=>scaledValue (qBFFamilySlice φ t) r-α*Real.log (r/μ)) atTop (𝓝 β)
  normalBF : Tendsto (scaledNormal (qBFFamilySlice φ t) (deriv (qBFFamilySlice φ t))) atTop (𝓝 α)
  energyUV : Tendsto (fun r=>qBFFamilySlice m t r/γ+
     (3/4-1/(2*Real.log (r/μ)))*(scaledValue (qBFFamilySlice φ t) r)^2) atTop (𝓝 energy)

namespace LegacyQuarticPhysicalInputs
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
include I A

def ends:LegacyQuarticPhysicalEnds R γ lam μ t h m χ φ where
  k:=legacyHorizonGravity R γ h I.H.dH I.H.φH
  d₀:=I.H.dH
  p₀:=I.H.pH
  p₁:=I.H.p1H
  l:=γ*R*I.H.pH^2
  B₀:=qBFQuarticForce h I.H.φH
  U₀:=qBFQuarticCurvature h I.H.φH
  α:=I.α
  β:=I.β
  energy:=I.energy
  γpos:=I.γpos
  angularPos:=I.angularPos
  scalePos:=I.scalePos
  blackPos:=I.blackPos
  horizon:=I.H.actual_legacy_HorizonLimits A I.blackPos lam μ
  lapseUV:=I.lapseUV
  valueBF:=I.valueBF
  normalBF:=I.normalBF
  energyUV:=I.energyUV

theorem actual_background:WeylBackground (legacyQuarticProblem R γ lam μ t h m χ φ):=
  (I.ends A).actual_original_legacy_WeylBackground A

end LegacyQuarticPhysicalInputs

#print axioms LegacyQuarticPhysicalInputs.actual_background
end AdS4CFT3.Scalar.Thermal.Homogeneous
