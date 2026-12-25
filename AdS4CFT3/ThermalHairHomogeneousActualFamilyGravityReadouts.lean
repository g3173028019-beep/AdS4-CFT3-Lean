import AdS4CFT3.ThermalHairHomogeneousActualFamilyHorizonCharge
import AdS4CFT3.ThermalHairHomogeneousStaticArealChartGravityJet

/-! # The actual nonlinear family gravity and its fixed-coordinate tangent are the physical profiles

The nonlinear Hawking gravity profile is K=D F′. On the same
actual physical background its value is the true real
actualGravityProfile, not a separate assigned metric function.
The genuine ordinary parameter derivative D δF′+K ρ is exactly
the actual static metric gravity variation whenever its original
Eulerian blackening agrees with the regular static reconstruction.
All derivative matches use local exterior equality, so no
differentiability of the static coordinate through the horizon
is assumed in these finite-radius identities.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem PhysicalBackgroundStaticFamily.actual_family_gravity_match
    {P:PhysicalWeylProblem} (B:WeylBackground P) {t:ℝ}
    (C:PhysicalBackgroundStaticFamily (P:=P) t):
    EqOn (fun r=>C.family.actualGravityFamily (t,r)) (realLift (actualGravityProfile P)) (Ioi P.R):=by
  intro r hr
  have F:=C.actual_family_blackening_match B
  have eq:C.family.blackening t=ᶠ[𝓝 r] realLift (fun x=>P.s x/P.d x):=
    by filter_upwards [Ioi_mem_nhds (show P.R<r from hr)] with x hx using F hx
  have G:=actual_real_constraint_first_jets B.geom
  have D:DifferentiableAt ℝ (fun x=>P.s x/P.d x) r:=
    (G.speed r hr).differentiableAt.div (G.lapse r hr).differentiableAt (B.lapse r hr)
  have f:deriv (C.family.blackening t) r=((deriv (fun x=>P.s x/P.d x) r:ℝ):ℂ):=
    eq.deriv_eq.trans D.hasDerivAt.ofReal_comp.deriv
  change C.family.d r*deriv (C.family.blackening t) r=(actualGravityProfile P r:ℂ)
  rw [C.lapse_eq,f,actualGravityProfile_eq_physical_normal B hr]
  unfold realLift
  push_cast <;> rfl

theorem PhysicalBackgroundStaticFamily.actual_family_gravity_variation_match
    {P:PhysicalWeylProblem} (B:WeylBackground P) {t:ℝ}
    (C:PhysicalBackgroundStaticFamily (P:=P) t) {J:ℂ}
    (F:EqOn C.family.fixedParamBlack (actualStaticBlackeningVariation P J C.family.fixedParamScalar) (Ioi P.R)):
    EqOn C.family.actualGravityEulerianVariation
      (actualStaticGravityVariation P J C.family.fixedParamScalar C.family.fixedParamLapse) (Ioi P.R):=by
  intro r hr
  have eq:C.family.fixedParamBlack=ᶠ[𝓝 r] actualStaticBlackeningVariation P J C.family.fixedParamScalar:=
    by filter_upwards [Ioi_mem_nhds (show P.R<r from hr)] with x hx using F hx
  have K:C.family.actualGravityFamily (t,r)=realLift (actualGravityProfile P) r:=C.actual_family_gravity_match B hr
  unfold StaticArealFamily.actualGravityEulerianVariation actualStaticGravityVariation
  rw [C.lapse_eq,eq.deriv_eq,K]
  rfl

#print axioms PhysicalBackgroundStaticFamily.actual_family_gravity_match
#print axioms PhysicalBackgroundStaticFamily.actual_family_gravity_variation_match
end AdS4CFT3.Scalar.Thermal.Homogeneous
