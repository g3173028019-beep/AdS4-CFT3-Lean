import AdS4CFT3.ThermalHairHomogeneousLegacyUniformArealEquilibria
import AdS4CFT3.ThermalHairHomogeneousSingleRadialPhysicalResponse

/-! # Construct the full canonical physical saddle from the weak family at its base

The weak ordinary first-jet family already contains all
actual static nonlinear radial equations. Its base is
therefore a true single exterior radial solution. The
single-saddle physical construction uses the harmless
constant dummy parameter chart, not the derivative of
the nonconstant compact family. All base geometry and
horizon/UV data agree definitionally, so the canonical
Fredholm/Jost/static response exists on the original
nonconstant chart without any joint C² assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem LegacyUniformArealEquilibria.actual_single_radial_equilibrium
    {R γ t h:ℝ} {m χ φ p:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) m χ φ p)
    (Fpos:∀r>R,0<qBFMetricBlack m t r):
    LegacyRadialQuarticEquilibrium R γ h (qBFFamilySlice m t) (qBFFamilySlice χ t) (qBFFamilySlice φ t):=by
  refine ⟨A.radius,Fpos,fun r hr=>A.scalarJet.fixed_radial_jet hr,A.scalarRadial2,?_,?_,A.background.kg⟩
  · intro r hr
    exact (A.massJet.fixed_radial_jet hr).hasDerivAt.congr_deriv (A.mass r hr).self_of_nhds
  · intro r hr
    exact (A.lapseJet.fixed_radial_jet hr).hasDerivAt.congr_deriv (A.lapse r hr).self_of_nhds

def LegacyQuarticPhysicalInputs.constant_base
    {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ):
    LegacyQuarticPhysicalInputs R γ lam μ t h
        (radialConstantFamily (qBFFamilySlice m t))
        (radialConstantFamily (qBFFamilySlice χ t))
        (radialConstantFamily (qBFFamilySlice φ t)) where
  H:=⟨I.H.dH,I.H.φH,I.H.pH,I.H.p1H,I.H.lapsePos,I.H.gravityPos,I.H.massTip,I.H.lapseTip,
    I.H.scalarTip,I.H.gradientTip,I.H.gradientNormal⟩
  α:=I.α
  β:=I.β
  energy:=I.energy
  γpos:=I.γpos
  angularPos:=I.angularPos
  scalePos:=I.scalePos
  blackPos:=I.blackPos
  lapseUV:=I.lapseUV
  valueBF:=I.valueBF
  normalBF:=I.normalBF
  energyUV:=I.energyUV

theorem LegacyUniformArealEquilibria.actual_weak_canonical_response_exists
    {R γ lam μ t h:ℝ} {m χ φ p:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) m χ φ p)
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ):
    Nonempty (LegacyQuarticCanonicalResponse I):=by
  have B:=A.actual_single_radial_equilibrium I.blackPos
  obtain ⟨C⟩:=I.constant_base.actual_canonical_response_exists (B.constant_family_equilibrium t)
  exact ⟨⟨C.τ,C.J,C.k,C.horizon,C.background,C.opticalBoundary,C.opticalHorizon,C.staticMetric⟩⟩

#print axioms LegacyUniformArealEquilibria.actual_weak_canonical_response_exists
end AdS4CFT3.Scalar.Thermal.Homogeneous
