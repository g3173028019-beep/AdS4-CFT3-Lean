import AdS4CFT3.ThermalHairHomogeneousLegacyPhysicalGeometry
import AdS4CFT3.ThermalHairHomogeneousLegacyArealUVGeometry
import AdS4CFT3.ThermalHairHomogeneousPhysicalWeylBackgroundCompletion

/-!
# The original nonlinear quartic areal equilibrium family supplies the whole physical Weyl background

Take the original real `QBFArealEquilibria` at the
exact BF quartic potential and its original first and
second derivatives. True positive exterior blackening,
nonextremal regular horizon jets, actual BF trace,
normalized lapse, and finite BF-renormalized energy
are precisely the original physical endpoint inputs.
From them derive actual constraint geometry, the
sublinear mass, true speed and ell UV limits, and
then the complete current WeylBackground. No separate
background matching or physical compact potential
bounds are assumed. The physical problem is defined
from the original nonlinear family itself.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def legacyQuarticProblem (R γ lam μ t h:ℝ) (m χ φ:QBFArealChart→ℝ):PhysicalWeylProblem:=
  legacyActualWeylProblem R γ lam μ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ

structure LegacyQuarticPhysicalEnds (R γ lam μ t h:ℝ) (m χ φ:QBFArealChart→ℝ) where
  k : ℝ
  d₀ : ℝ
  p₀ : ℝ
  p₁ : ℝ
  l : ℝ
  B₀ : ℝ
  U₀ : ℝ
  α : ℝ
  β : ℝ
  energy : ℝ
  γpos : 0<γ
  angularPos : 0<lam
  scalePos : 0<μ
  blackPos : ∀r>R,0<qBFMetricBlack m t r
  horizon : let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M
  lapseUV : Tendsto (qBFMetricLapse χ t) atTop (𝓝 1)
  valueBF : Tendsto (fun r=>scaledValue (qBFFamilySlice φ t) r-α*Real.log (r/μ)) atTop (𝓝 β)
  normalBF : Tendsto (scaledNormal (qBFFamilySlice φ t) (deriv (qBFFamilySlice φ t))) atTop (𝓝 α)
  energyUV : Tendsto (fun r=>qBFFamilySlice m t r/γ+
    (3/4-1/(2*Real.log (r/μ)))*(scaledValue (qBFFamilySlice φ t) r)^2) atTop (𝓝 energy)

namespace LegacyQuarticPhysicalEnds
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (E:LegacyQuarticPhysicalEnds R γ lam μ t h m χ φ)
include E

theorem sublinear_mass:
    Tendsto (fun r=>qBFFamilySlice m t r/r) atTop (𝓝 0):=
  actual_BF_energy_sublinear_mass E.scalePos E.γpos.ne' E.valueBF E.energyUV

theorem actual_speed_UV:
    Tendsto (fun r=>(legacyQuarticProblem R γ lam μ t h m χ φ).s r/r^2) atTop (𝓝 1):=by
  change Tendsto (fun r=>legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t) r/r^2) atTop (𝓝 1)
  apply legacy_speed_scaled_limit E.lapseUV
  exact legacy_blackening_scaled_limit (Eventually.of_forall fun _=>rfl) E.sublinear_mass

theorem actual_ell_UV:
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    Tendsto (fun r=>ellR r (P.d r) (P.s r) (P.Z r) P.lam) atTop (𝓝 (lam+2)):=by
  apply legacy_ell_limit_from_mass_and_BF (R:=R) (γ:=γ) (lam:=lam) (h:=h) (φ:=qBFFamilySlice φ t)
    (D:=qBFMetricLapse χ t) (F:=qBFMetricBlack m t) (m:=qBFFamilySlice m t)
    (p:=deriv (qBFFamilySlice φ t)) (V:=fun x=>qBFPotential h (φ (t,x))) E.scalePos
    E.valueBF E.normalBF E.lapseUV E.sublinear_mass
  · intro r hr
    rfl
  · intro r hr
    rfl

theorem actual_original_legacy_WeylBackground
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom):
    WeylBackground (legacyQuarticProblem R γ lam μ t h m χ φ):=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  have G:ConstraintGeometry P.R (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) (realLift P.M) P.g:=
    legacy_actual_Weyl_background_constraint_geometry A E.blackPos lam μ
  apply actual_WeylBackground_from_quartic_BF (P:=P) (k:=E.k) (d₀:=E.d₀) (p₀:=E.p₀)
    (p₁:=E.p₁) (l:=E.l) (B₀:=E.B₀) (U₀:=E.U₀) E.γpos E.angularPos E.scalePos G E.horizon
    (φ:=qBFFamilySlice φ t) (h:=h) (α:=E.α) (β:=E.β)
  · intro r hr
    rfl
  · intro r hr
    rfl
  · exact E.valueBF
  · exact E.normalBF
  · exact E.lapseUV
  · exact E.actual_speed_UV
  · exact E.actual_ell_UV

end LegacyQuarticPhysicalEnds

#print axioms LegacyQuarticPhysicalEnds.actual_original_legacy_WeylBackground
end AdS4CFT3.Scalar.Thermal.Homogeneous
