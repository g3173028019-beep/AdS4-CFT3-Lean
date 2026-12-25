import AdS4CFT3.ThermalHairHomogeneousCompactODELocalProfiles
import AdS4CFT3.ThermalHairHomogeneousCompactOriginalCoefficientRadial

/-! # A reduced genuine original compact quartic branch supplies the full weak-family interface

Only the actual compact mass, lapse-field χ, scalar and
its first radial gradient need independent local Banach
parameter readouts. All other local profiles are the
literal solved nonlinear compact coefficients. The mass,
lapse, scalar and divergence-form KG equations are
original nonlinear equations; the radial second jet
condition follows from the same ordinary equations and
the scalar-gradient's radial differentiability. No
additional compact momentum or mass-normal parameter
profile is postulated.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

structure LegacyCompactReducedQuarticFamily (γ t h:ℝ) (R:ℝ→ℝ)
    (m χ φ gφ:ℝ→ℝ→ℝ):Prop where
  massProfile : ∀u∈Ioo (0:ℝ) 1,CompactLocalRealReadout t u m
  lapseProfile : ∀u∈Ioo (0:ℝ) 1,CompactLocalRealReadout t u χ
  scalarProfile : ∀u∈Ioo (0:ℝ) 1,CompactLocalRealReadout t u φ
  scalarGradientProfile : ∀u∈Ioo (0:ℝ) 1,CompactLocalRealReadout t u gφ
  mass : ∀ᶠ s in 𝓝 t,∀u∈Ioo (0:ℝ) 1,
    HasDerivAt (m s) (compactOriginalMassSlope γ h R m φ gφ s u) u
  lapse : ∀ᶠ s in 𝓝 t,∀u∈Ioo (0:ℝ) 1,
    HasDerivAt (χ s) (compactOriginalLapseSlope γ R gφ s u) u
  scalar : ∀ᶠ s in 𝓝 t,∀u∈Ioo (0:ℝ) 1,HasDerivAt (φ s) (gφ s u) u
  kg : ∀ᶠ s in 𝓝 t,∀u∈Ioo (0:ℝ) 1,
    HasDerivAt (compactOriginalMomentum R m χ gφ s) (compactOriginalMomentumSlope h R χ φ s u) u
  scalarGradientRadial : ∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (gφ t) u

namespace LegacyCompactReducedQuarticFamily
variable {γ t h:ℝ} {R:ℝ→ℝ} {m χ φ gφ:ℝ→ℝ→ℝ}
    (Q:LegacyCompactReducedQuarticFamily γ t h R m χ φ gφ)
include Q

theorem actual_mass_first_jet (D:DifferentiableAt ℝ R t) (Rp:0<R t):
    LegacyCompactRadialFamilyFirstJet t m (compactOriginalMassSlope γ h R m φ gφ):=by
  refine ⟨fun u U=>(Q.massProfile u U).local_uniform_readout,?_,Q.mass,?_⟩
  · intro u U
    exact (CompactLocalRealReadout.actual_mass_slope U D Rp γ h (Q.massProfile u U) (Q.scalarProfile u U)
      (Q.scalarGradientProfile u U)).local_uniform_readout
  · intro u U
    exact compactOriginalMassSlope_diff γ h U.1 Rp (Q.mass.self_of_nhds u U).differentiableAt
      (Q.scalar.self_of_nhds u U).differentiableAt (Q.scalarGradientRadial u U)

theorem actual_lapse_first_jet (D:DifferentiableAt ℝ R t) (Rp:0<R t):
    LegacyCompactRadialFamilyFirstJet t χ (compactOriginalLapseSlope γ R gφ):=by
  refine ⟨fun u U=>(Q.lapseProfile u U).local_uniform_readout,?_,Q.lapse,?_⟩
  · intro u U
    exact (CompactLocalRealReadout.actual_lapse_slope U D Rp γ (Q.scalarGradientProfile u U)).local_uniform_readout
  · intro u U
    exact compactOriginalLapseSlope_diff γ U.1 Rp (Q.scalarGradientRadial u U)

theorem actual_scalar_first_jet:
    LegacyCompactRadialFamilyFirstJet t φ gφ:=
  ⟨fun u U=>(Q.scalarProfile u U).local_uniform_readout,
    fun u U=>(Q.scalarGradientProfile u U).local_uniform_readout,Q.scalar,Q.scalarGradientRadial⟩

theorem actual_momentum_first_jet (D:DifferentiableAt ℝ R t) (Rp:0<R t):
    LegacyCompactRadialFamilyFirstJet t (compactOriginalMomentum R m χ gφ) (compactOriginalMomentumSlope h R χ φ):=by
  refine ⟨?_,?_,Q.kg,?_⟩
  · intro u U
    exact (CompactLocalRealReadout.actual_momentum U D Rp (Q.massProfile u U)
      (Q.lapseProfile u U) (Q.scalarGradientProfile u U)).local_uniform_readout
  · intro u U
    exact (CompactLocalRealReadout.actual_momentum_slope U D h (Q.lapseProfile u U)
      (Q.scalarProfile u U)).local_uniform_readout
  · intro u U
    exact compactOriginalMomentumSlope_diff h U.1 (Q.lapse.self_of_nhds u U).differentiableAt
      (Q.scalar.self_of_nhds u U).differentiableAt

theorem actual_full_compact_family (D:DifferentiableAt ℝ R t) (Rp:0<R t):
    LegacyCompactOnShellFamily γ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) R m χ φ
      (compactOriginalMomentum R m χ gφ) (compactOriginalMassSlope γ h R m φ gφ)
      (compactOriginalLapseSlope γ R gφ) gφ (compactOriginalMomentumSlope h R χ φ):=by
  refine ⟨Q.actual_mass_first_jet D Rp,Q.actual_lapse_first_jet D Rp,Q.actual_scalar_first_jet,
    Q.actual_momentum_first_jet D Rp,fun u _=>qBFPotential_to_force h _,fun u _=>qBFForce_to_curvature h _,?_⟩
  filter_upwards [D.continuousAt.eventually (Ioi_mem_nhds Rp)] with s rs
  exact compactOriginalMassJacobian_equations γ h R m χ φ gφ s rs

end LegacyCompactReducedQuarticFamily

#print axioms LegacyCompactReducedQuarticFamily.actual_full_compact_family
end AdS4CFT3.Scalar.Thermal.Homogeneous
