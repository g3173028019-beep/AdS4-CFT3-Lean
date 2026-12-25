import AdS4CFT3.ThermalHairHomogeneousLegacyRealJacobiBridge
import AdS4CFT3.ThermalHairHomogeneousActualStaticForcedCompleteness

/-!
# Match the original real static Jacobi problem with the actual finite-hair physical chart

An original real areal background D,F,φ,v1,v2 is
identified with P on the open exterior by D=d,
DF=s, φ′=p, v1=b and v2=M. These are physical
background identifications, not an equality of
assumed perturbation operators. The exact old
charge-forced Jacobi equation is transported to
the actual P master, including true derivatives
of backreaction and rp, via local equality on
the exterior. The same old mass-current J then
becomes the actual independent static charge.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

structure LegacyPhysicalJacobiMatch (P:PhysicalWeylProblem) (D F φ v1 v2:ℝ→ℝ):Prop where
  lapse : EqOn D P.d (Ioi P.R)
  speed : EqOn (fun r=>D r*F r) P.s (Ioi P.R)
  gradient : EqOn (deriv φ) P.p (Ioi P.R)
  force : EqOn v1 P.b (Ioi P.R)
  mass : EqOn v2 P.M (Ioi P.R)

theorem LegacyPhysicalJacobiMatch.backreaction_derivative
    {P:PhysicalWeylProblem} {D F φ v1 v2:ℝ→ℝ}
    (M:LegacyPhysicalJacobiMatch P D F φ v1 v2) {r:ℝ} (hr:P.R<r):
    deriv (backreaction (fun t:ℝ=>((D t*F t:ℝ):ℂ)) (fun t:ℝ=>((deriv φ t:ℝ):ℂ))) r=
      deriv (backreaction (realLift P.s) (realLift P.p)) r:=by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  unfold backreaction realLift
  dsimp only
  rw [show D x*F x=P.s x from M.speed hx,show deriv φ x=P.p x from M.gradient hx]

theorem LegacyPhysicalJacobiMatch.hair_slope_derivative
    {P:PhysicalWeylProblem} {D F φ v1 v2:ℝ→ℝ}
    (M:LegacyPhysicalJacobiMatch P D F φ v1 v2) {r:ℝ} (hr:P.R<r):
    deriv (staticArealHairSlope (fun t:ℝ=>((deriv φ t:ℝ):ℂ))) r=
      deriv (staticArealHairSlope (realLift P.p)) r:=by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  unfold staticArealHairSlope realLift
  dsimp only
  rw [show deriv φ x=P.p x from M.gradient hx]

theorem LegacyPhysicalJacobiMatch.actual_master_from_legacy
    {P:PhysicalWeylProblem} {D F φ v1 v2 w:ℝ→ℝ} {J:ℝ}
    (M:LegacyPhysicalJacobiMatch P D F φ v1 v2)
    (G:QBFJacobiBackground P.R P.g D F φ v1)
    (H:QBFLoadedMode P.R D F (qBFJacobiLoad P.g J D F φ v2 w) w):
    staticArealForcedMaster P.R P.g J (realLift P.d) (realLift P.s) (realLift P.p)
      (realLift P.M) (realLift w) (deriv (realLift w)):=by
  intro r hr
  have E:=legacy_real_loaded_mode_to_static_master G H r hr
  have Q:scalarMomentum (realLift P.s) (deriv (realLift w))=ᶠ[𝓝 r]
      scalarMomentum (fun t:ℝ=>((D t*F t:ℝ):ℂ)) (deriv (fun t:ℝ=>(w t:ℂ))) :=by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    unfold scalarMomentum realLift
    dsimp only
    rw [show D x*F x=P.s x from M.speed hx]
  apply (E.congr_of_eventuallyEq Q).congr_deriv
  unfold masterLoad realLift
  rw [M.backreaction_derivative hr,M.hair_slope_derivative hr]
  unfold realLift
  dsimp only
  rw [show D r*F r=P.s r from M.speed hr,show D r=P.d r from M.lapse hr,
    show v2 r=P.M r from M.mass hr]

theorem LegacyPhysicalJacobiMatch.actual_charge_from_legacy
    {P:PhysicalWeylProblem} {D F φ v1 v2 m w:ℝ→ℝ} {J:ℝ}
    (M:LegacyPhysicalJacobiMatch P D F φ v1 v2) (B:WeylBackground P)
    (H:∀r>P.R,qBFJacobiCurrent P.g D F φ m w r=J):
    ∀r>P.R,staticArealCharge P.g (realLift P.d) (realLift P.s) (realLift P.p)
      (fun r:ℝ=> -2*(m r:ℂ)/(r:ℂ)) (realLift w) r=(J:ℂ):=by
  intro r hr
  have E:=legacy_real_mass_charge_match (B.geom.radius.trans hr).ne' (γ:=P.g) D F φ m w
  rw [H r hr] at E
  unfold staticArealCharge backgroundMomentum at E ⊢
  simp only [realLift] at E ⊢
  rw [show D r*F r=P.s r from M.speed hr,show D r=P.d r from M.lapse hr,
    show deriv φ r=P.p r from M.gradient hr] at E
  exact E.symm

theorem LegacyPhysicalJacobiMatch.actual_lapse_from_legacy
    {P:PhysicalWeylProblem} {D F φ v1 v2 m z w:ℝ→ℝ}
    (M:LegacyPhysicalJacobiMatch P D F φ v1 v2)
    (H:QBFJacobiTangent P.R P.g D F φ v1 v2 m z w):
    ∀r>P.R,HasDerivAt (fun r:ℝ=> -(z r:ℂ))
      (2*(P.g:ℂ)*(r:ℂ)*realLift P.p r*deriv (realLift w) r) r:=by
  intro r hr
  apply (H.lapse r hr).ofReal_comp.neg.congr_deriv
  unfold realLift
  rw [(H.scalar r hr).hasDerivAt.ofReal_comp.deriv]
  unfold qBFJacobiLapseLoad
  rw [show deriv φ r=P.p r from M.gradient hr]
  push_cast
  ring

#print axioms LegacyPhysicalJacobiMatch.actual_master_from_legacy
#print axioms LegacyPhysicalJacobiMatch.actual_charge_from_legacy
end AdS4CFT3.Scalar.Thermal.Homogeneous
