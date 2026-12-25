import AdS4CFT3.ThermalHairHomogeneousStaticArealPathDifferentiation
import AdS4CFT3.ThermalHairHomogeneousActualStaticCharge

/-!
# True static tangent of an on-shell differentiable family at fixed areal radius

A static family is specified by its genuine nonlinear
lapse, blackening, scalar force and potential rows. At
each fixed exterior radius, take parameter jets; mixed
radial-parameter derivative commutation is explicitly
supplied and no additional linearized equation is
assumed. The parameter derivatives then satisfy the
actual static Einstein and Klein–Gordon tangent
equations and have the genuine conserved charge J.
This is the geometric connector needed to compare
the independent static Jacobi basis with any actual
local two-parameter nonlinear family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

structure StaticArealFamily (R t:ℝ) (γ K:ℂ) where
  lapse : ℝ→ℝ→ℂ
  blackening : ℝ→ℝ→ℂ
  scalar : ℝ→ℝ→ℂ
  potential : ℝ→ℝ→ℂ
  force : ℝ→ℝ→ℂ
  mass : ℝ→ℝ→ℂ
  densityEquation : ∀r>R,∀ᶠ x in 𝓝 t,
    deriv (lapse x) r=γ*(r:ℂ)*lapse x r*(deriv (scalar x) r)^2
  angularEquation : ∀r>R,∀ᶠ x in 𝓝 t,
    lapse x r*(K-blackening x r-(r:ℂ)*deriv (blackening x) r-(r:ℂ)^2*potential x r)-
      (r:ℂ)*blackening x r*deriv (lapse x) r=0
  KGEquation : ∀r>R,∀ᶠ x in 𝓝 t,
    deriv (fun s:ℝ=>(s:ℂ)^2*lapse x s*blackening x s*deriv (scalar x) s) r=
      (r:ℂ)^2*lapse x r*force x r

namespace StaticArealFamily
variable {R t:ℝ} {γ K:ℂ} (A:StaticArealFamily R t γ K)
def d : ℝ→ℂ:=A.lapse t
def s (r:ℝ):ℂ:=A.lapse t r*A.blackening t r
def p : ℝ→ℂ:=deriv (A.scalar t)
def b : ℝ→ℂ:=A.force t
def M : ℝ→ℂ:=A.mass t

theorem black_eq {r:ℝ} (dn:A.d r≠0):
    black A.d A.s r=A.blackening t r:=by
  change A.lapse t r*A.blackening t r/A.lapse t r=A.blackening t r
  field_simp [show A.lapse t r≠0 from dn]

/-- These are the ordinary first parameter and radial mixed jets in a
fixed areal-radius chart. The KG commutation is stated as a jet of the
radial derivative of the actual background momentum, before using its
on-shell source equation. -/
structure PathJets (f ρ v:ℝ→ℂ) : Prop where
  scalarDiff : ∀r>R,DifferentiableAt ℝ v r
  blackDiff : ∀r>R,DifferentiableAt ℝ f r
  lapseDiff : ∀r>R,DifferentiableAt ℝ ρ r
  lapseJet : ∀r>R,HasDerivAt (fun x=>A.lapse x r) (A.d r*ρ r) t
  blackJet : ∀r>R,HasDerivAt (fun x=>A.blackening x r) (f r) t
  scalarJet : ∀r>R,HasDerivAt (fun x=>A.scalar x r) (v r) t
  gradientJet : ∀r>R,HasDerivAt (fun x=>deriv (A.scalar x) r) (deriv v r) t
  densityJet : ∀r>R,HasDerivAt (fun x=>deriv (A.lapse x) r) (deriv A.d r*ρ r+A.d r*deriv ρ r) t
  radialBlackJet : ∀r>R,HasDerivAt (fun x=>deriv (A.blackening x) r) (deriv f r) t
  potentialJet : ∀r>R,HasDerivAt (fun x=>A.potential x r) (2*γ*A.b r*v r) t
  forceJet : ∀r>R,HasDerivAt (fun x=>A.force x r) (A.M r*v r) t
  momentumDiff : ∀r>R,DifferentiableAt ℝ (linearKGMomentum A.d A.s A.p f ρ (deriv v)) r
  momentumRadialJet : ∀r>R,HasDerivAt
    (fun x=>deriv (fun s:ℝ=>(s:ℂ)^2*A.lapse x s*A.blackening x s*deriv (A.scalar x) s) r)
    (deriv (linearKGMomentum A.d A.s A.p f ρ (deriv v)) r) t

theorem original_density_tangent {f ρ v:ℝ→ℂ} (G:BackgroundJets R γ A.d A.s A.p A.b)
    (H:A.PathJets f ρ v) {r:ℝ} (hr:R<r):
    HasDerivAt ρ (2*γ*(r:ℂ)*A.p r*deriv v r) r:=by
  apply (H.lapseDiff r hr).hasDerivAt.congr_deriv
  have E:=actual_family_static_density_tangent (t:=t) (r:=(r:ℂ)) (γ:=γ)
    (d:=fun x=>A.lapse x r) (dr:=fun x=>deriv (A.lapse x) r) (profile:=fun x=>deriv (A.scalar x) r)
    (D:=A.d r) (p:=A.p r) (Dr:=deriv A.d r) (G.lapse_ne r hr)
    (G.lapse r hr).deriv rfl rfl
    (H.lapseJet r hr) (H.densityJet r hr) (H.gradientJet r hr) (A.densityEquation r hr)
  exact E

theorem original_angular_tangent {f ρ v:ℝ→ℂ} (G:BackgroundJets R γ A.d A.s A.p A.b)
    (H:A.PathJets f ρ v) {r:ℝ} (hr:R<r):
    f r+(r:ℂ)*deriv f r+(r:ℂ)*f r*(deriv A.d r/A.d r)+
      (r:ℂ)*black A.d A.s r*deriv ρ r+2*γ*(r:ℂ)^2*A.b r*v r=0:=by
  rw [A.black_eq (G.lapse_ne r hr)]
  exact actual_family_static_angular_tangent (t:=t) (r:=(r:ℂ)) (γ:=γ) (K:=K)
    (d:=fun x=>A.lapse x r) (black:=fun x=>A.blackening x r)
    (dr:=fun x=>deriv (A.lapse x) r) (frad:=fun x=>deriv (A.blackening x) r)
    (pot:=fun x=>A.potential x r) (D:=A.d r) (F:=A.blackening t r) (Dr:=deriv A.d r)
    (Fr:=deriv (A.blackening t) r) (U:=A.potential t r) (G.lapse_ne r hr) rfl rfl rfl rfl rfl
    (H.lapseJet r hr) (H.blackJet r hr) (H.densityJet r hr) (H.radialBlackJet r hr)
    (H.potentialJet r hr) (A.angularEquation r hr)

theorem original_KG_tangent {f ρ v:ℝ→ℂ} (H:A.PathJets f ρ v):
    ActualLinearKGRow R γ 0 A.d A.s A.p A.b A.M f ρ v (deriv v):=by
  intro r hr
  have D:=actual_family_static_scalar_force_tangent (t:=t) (r:=(r:ℂ)) (D:=A.d r) (b:=A.b r)
    (d:=fun x=>A.lapse x r) (force:=fun x=>A.force x r) (d0:=rfl) (b0:=rfl) (H.lapseJet r hr) (H.forceJet r hr)
  have V:deriv (linearKGMomentum A.d A.s A.p f ρ (deriv v)) r=
      (r:ℂ)^2*A.d r*(A.b r*ρ r+A.M r*v r):=
    (H.momentumRadialJet r hr).unique (D.congr_of_eventuallyEq (A.KGEquation r hr))
  simpa only [zero_pow (by norm_num:2≠0),zero_mul,zero_div,zero_add,V] using (H.momentumDiff r hr).hasDerivAt

theorem original_static_family_tangent {f ρ v:ℝ→ℂ} (G:BackgroundJets R γ A.d A.s A.p A.b)
    (H:A.PathJets f ρ v):
    StaticArealConstraintRows R γ A.d A.s A.p A.b f ρ v (deriv v)∧
      ActualLinearKGRow R γ 0 A.d A.s A.p A.b A.M f ρ v (deriv v):=by
  exact ⟨⟨fun r hr=>(H.scalarDiff r hr).hasDerivAt,H.blackDiff,
    fun r hr=>A.original_density_tangent G H hr,fun r hr=>A.original_angular_tangent G H hr⟩,
    A.original_KG_tangent H⟩

theorem original_static_family_conserved_charge {f ρ v:ℝ→ℂ} (G:BackgroundJets R γ A.d A.s A.p A.b)
    (H:A.PathJets f ρ v):
    ∃J:ℂ,(∀r>R,staticArealCharge γ A.d A.s A.p f v r=J)∧
      staticArealForcedMaster R γ J A.d A.s A.p A.M v (deriv v):=by
  obtain ⟨C,V⟩:=A.original_static_family_tangent G H
  obtain ⟨J,Q⟩:=actual_static_charge_constant G C
  exact ⟨J,Q,(actual_static_forced_master_equivalence G C Q).mp V⟩

end StaticArealFamily

#print axioms StaticArealFamily.original_static_family_conserved_charge
end AdS4CFT3.Scalar.Thermal.Homogeneous
