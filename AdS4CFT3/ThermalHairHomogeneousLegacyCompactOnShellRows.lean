import AdS4CFT3.ThermalHairHomogeneousLegacyCompactArealMixedJet
import AdS4CFT3.ThermalHairHomogeneousLegacyUniformArealEquilibria

/-! # Genuine nonlinear compact-coordinate Einstein–KG fields produce the weak areal chart

Use independent compact profiles of physical mass, χ, scalar
and true radial momentum together with their actual compact
derivatives. The literal compact equations use
  r=R/√u,  du/dr=−2u/r,
  D=exp(−χ), F=r²−1−2m/r.
The pullback to the moving areal chart yields the exact
original nonlinear equations and the ordinary mixed first
jets on every finite exterior radius. This provides a direct
first-order route from a real compactly parametrized
Einstein–scalar branch to the full physical Jacobi response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

def legacyCompactInverseAreal (R u:ℝ):ℝ:=R/Real.sqrt u

theorem legacyCompactInverseAreal_pullback {R r:ℝ} (Rp:0<R) (rp:0<r):
    legacyCompactInverseAreal R (physicalArealCompactCoordinate R r)=r:=by
  unfold legacyCompactInverseAreal physicalArealCompactCoordinate
  rw [Real.sqrt_sq (div_nonneg Rp.le rp.le)]
  field_simp [Rp.ne',rp.ne']

def legacyCompactChart (R:ℝ→ℝ) (F:ℝ→ℝ→ℝ) (x:QBFArealChart):ℝ:=
  legacyCompactArealPull R F x.1 x.2

structure LegacyCompactOnShellRows (γ:ℝ) (V v1:ℝ→ℝ) (R:ℝ→ℝ)
    (m χ φ P dm dχ dφ dP:ℝ→ℝ→ℝ) (s:ℝ) : Prop where
  mass : ∀u∈Ioo (0:ℝ) 1,
    let r:=legacyCompactInverseAreal (R s) u
    let F:=r^2-1-2*m s u/r
    dm s u*(-2*u/r)=γ*r^2*(F*(dφ s u*(-2*u/r))^2/2+V (φ s u))
  lapse : ∀u∈Ioo (0:ℝ) 1,
    let r:=legacyCompactInverseAreal (R s) u
    dχ s u*(-2*u/r)=-(γ*r)*(dφ s u*(-2*u/r))^2
  momentum : ∀u∈Ioo (0:ℝ) 1,
    let r:=legacyCompactInverseAreal (R s) u
    let F:=r^2-1-2*m s u/r
    P s u=Real.exp (-(χ s u))*r^2*F*(dφ s u*(-2*u/r))
  kg : ∀u∈Ioo (0:ℝ) 1,
    let r:=legacyCompactInverseAreal (R s) u
    dP s u*(-2*u/r)=Real.exp (-(χ s u))*r^2*v1 (φ s u)

structure LegacyCompactOnShellFamily (γ t:ℝ) (V v1 v2:ℝ→ℝ) (R:ℝ→ℝ)
    (m χ φ P dm dχ dφ dP:ℝ→ℝ→ℝ) : Prop where
  mass : LegacyCompactRadialFamilyFirstJet t m dm
  lapse : LegacyCompactRadialFamilyFirstJet t χ dχ
  scalar : LegacyCompactRadialFamilyFirstJet t φ dφ
  momentum : LegacyCompactRadialFamilyFirstJet t P dP
  potential : ∀u∈Ioo (0:ℝ) 1,HasDerivAt V (v1 (φ t u)) (φ t u)
  force : ∀u∈Ioo (0:ℝ) 1,HasDerivAt v1 (v2 (φ t u)) (φ t u)
  equations : ∀ᶠ s in 𝓝 t,LegacyCompactOnShellRows γ V v1 R m χ φ P dm dχ dφ dP s

namespace LegacyCompactOnShellFamily
variable {γ t:ℝ} {V v1 v2:ℝ→ℝ} {R:ℝ→ℝ}
    {m χ φ P dm dχ dφ dP:ℝ→ℝ→ℝ}
    (C:LegacyCompactOnShellFamily γ t V v1 v2 R m χ φ P dm dχ dφ dP)
include C

theorem actual_scalar_radial_second {r:ℝ} (Rp:0<R t) (hr:R t<r):
    DifferentiableAt ℝ (deriv (qBFFamilySlice (legacyCompactChart R φ) t)) r:=by
  let u:=physicalArealCompactCoordinate (R t) r
  have U:=physicalArealCompact_mem Rp hr
  have Ur:=legacyCompactArealRadial_jet (R:=R t) (Rp.trans hr).ne'
  have G:=((C.scalar.radial2 u U).hasDerivAt.comp r Ur).differentiableAt
  have X:DifferentiableAt ℝ (legacyCompactArealRadial (R t)) r:=
    ((Ur.const_mul (-2)).fun_div (hasDerivAt_id' r) (Rp.trans hr).ne').differentiableAt
  apply (G.fun_mul X).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact ((C.scalar.radial.self_of_nhds _ (physicalArealCompact_mem Rp hx)).comp x
    (legacyCompactArealRadial_jet (Rp.trans hx).ne')).deriv

end LegacyCompactOnShellFamily

#print axioms LegacyCompactOnShellFamily.actual_scalar_radial_second
end AdS4CFT3.Scalar.Thermal.Homogeneous
