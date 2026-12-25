import AdS4CFT3.ThermalHairHomogeneousLegacyArealBackgroundRedshift
import AdS4CFT3.ThermalHairHomogeneousLegacyPhysicalJacobiProblem

/-!
# Construct the current physical geometry directly from the original on-shell family

The original on-shell real static family determines
the physical lapse D, speed S=DF, scalar gradient,
potential force and mass and the genuine derived
redshift Z. With positive exterior blackening the
actual real equations become precisely the complex
ConstraintGeometry rows of the current compact
spectral chart, including the redshift derivative
and the exact KG scalar gradient. This removes the
need to postulate an independent current geometry
for the historical real family. Remaining physical
horizon and BF asymptotic hypotheses will construct
the full WeylBackground packet separately.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency

def legacyActualWeylProblem (R γ lam μ t:ℝ) (V v1 v2:ℝ→ℝ)
    (m χ φ:QBFArealChart→ℝ):PhysicalWeylProblem where
  R:=R
  g:=γ
  lam:=lam
  mu:=μ
  d:=qBFMetricLapse χ t
  s:=legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t)
  Z:=legacyArealRedshift γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
    (deriv (qBFFamilySlice φ t)) (fun r=>V (φ (t,r)))
  p:=deriv (qBFFamilySlice φ t)
  b:=fun r=>v1 (φ (t,r))
  M:=fun r=>v2 (φ (t,r))

theorem legacyActualWeylProblem_match (R γ lam μ t:ℝ) (V v1 v2:ℝ→ℝ) (m χ φ:QBFArealChart→ℝ):
    LegacyPhysicalJacobiMatch (legacyActualWeylProblem R γ lam μ t V v1 v2 m χ φ)
      (qBFMetricLapse χ t) (qBFMetricBlack m t) (qBFFamilySlice φ t)
      (fun r=>v1 (φ (t,r))) (fun r=>v2 (φ (t,r))):=
  ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩

theorem legacy_actual_Weyl_background_constraint_geometry
    {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t V v1 v2 m χ φ mom)
    (Fpos:∀r>R,0<qBFMetricBlack m t r) (lam μ:ℝ):
    let P:=legacyActualWeylProblem R γ lam μ t V v1 v2 m χ φ
    ConstraintGeometry P.R (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) (realLift P.M) P.g:=by
  let P:=legacyActualWeylProblem R γ lam μ t V v1 v2 m χ φ
  have dpos(r:ℝ):0<P.d r:=Real.exp_pos _
  have spos(r:ℝ)(hr:R<r):0<P.s r:=mul_pos (dpos r) (Fpos r hr)
  refine ⟨A.radius,fun r hr=>Complex.ofReal_ne_zero.mpr (spos r hr).ne',?_,?_,?_,?_,?_⟩
  · intro r hr
    have L:HasDerivAt P.d (γ*r*(P.p r)^2*P.d r) r:=A.background.lapse r hr
    apply L.ofReal_comp.congr_deriv
    unfold lapseJet realLift
    push_cast
    change (γ:ℂ)*(r:ℂ)*(P.p r:ℂ)^2*(P.d r:ℂ)=(P.d r:ℂ)*(γ:ℂ)*(r:ℂ)*(P.p r:ℂ)^2
    ring
  · intro r hr
    have S:HasDerivAt P.s (P.Z r-γ*r*(P.p r)^2*P.s r) r:=by
      apply (legacy_areal_speed_radial_jet A hr).congr_deriv
      unfold P legacyActualWeylProblem legacyArealRedshift
      ring
    apply S.ofReal_comp.congr_deriv
    unfold speedJet realLift
    push_cast
    change (P.Z r:ℂ)-(γ:ℂ)*(r:ℂ)*(P.p r:ℂ)^2*(P.s r:ℂ)=
      (P.Z r:ℂ)-(γ:ℂ)*(r:ℂ)*(P.p r:ℂ)^2*(P.s r:ℂ)
    rfl
  · intro r hr
    have Z:HasDerivAt P.Z (2*(P.d r+P.s r)/r^2-2*γ*(P.p r)^2*P.s r) r:=
      legacy_areal_redshift_radial_jet A hr (spos r hr).ne'
    apply Z.ofReal_comp.congr_deriv
    unfold redshiftJet realLift
    push_cast <;> rfl
  · intro r hr
    have p:HasDerivAt P.p (P.d r*P.b r/P.s r-2*P.p r/r-P.Z r*P.p r/P.s r+γ*r*(P.p r)^3) r:=
      legacy_areal_gradient_radial_jet A hr (spos r hr).ne'
    apply p.ofReal_comp.congr_deriv
    unfold scalarGradientJet realLift
    push_cast <;> rfl
  · intro r hr
    have b:HasDerivAt P.b (P.M r*P.p r) r:=legacy_areal_force_radial_jet A hr
    apply b.ofReal_comp.congr_deriv
    unfold realLift
    push_cast <;> rfl

#print axioms legacy_actual_Weyl_background_constraint_geometry
end AdS4CFT3.Scalar.Thermal.Homogeneous
