import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPhysicalBackground
import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularTip

/-! # True finite-hair high-angular regular force quotient at the moving tip

The normalized Schur force quotient superficially divides
by the vanishing speed. The genuine on-shell KG gradient
row instead expresses it in terms of ordinary physical
p=φ_r and p'=φ_rr, with no division by the speed. This is
the exact regular quantity whose joint limit is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

theorem original_physical_angular_force_ratio
    {d s Z p b M:ℝ→ℝ} {g r:ℝ} (rn:r≠0) (sn:s r≠0):
    Tip.forceRatio (physicalBackground d s Z p b M g r)=
      r^3*(p r*Z r-d r*b r)/s r:=by
  unfold Tip.forceRatio qforce
  rw [excess_exact]
  dsimp [data,physicalBackground]
  field_simp [rn,sn] <;> ring

theorem original_quartic_angular_force_ratio_regular
    {R γ lam μ t h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    {r:ℝ} (hr:R<r) (sn:(legacyQuarticProblem R γ lam μ t h m χ φ).s r≠0):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    Tip.forceRatio (physicalBackground P.d P.s P.Z P.p P.b P.M P.g r)=
      -r^3*deriv P.p r-2*r^2*P.p r+γ*r^4*(P.p r)^3:=by
  dsimp only
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  have rp:=A.radius.trans hr
  have eq:=original_physical_angular_force_ratio
    (d:=P.d) (s:=P.s) (Z:=P.Z) (p:=P.p) (b:=P.b) (M:=P.M) (g:=P.g) rp.ne' sn
  rw [eq]
  have J:=legacy_areal_gradient_radial_jet A hr sn
  have E:deriv P.p r=P.d r*P.b r/P.s r-2*P.p r/r-P.Z r*P.p r/P.s r+γ*r*(P.p r)^3:=J.deriv
  rw [E]
  field_simp [rp.ne',sn] <;> ring

#print axioms original_quartic_angular_force_ratio_regular
end AdS4CFT3.Scalar.Thermal.Homogeneous

