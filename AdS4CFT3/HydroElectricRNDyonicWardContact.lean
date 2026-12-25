import AdS4CFT3.HydroElectricRNDyonicMagneticEnergyDivisors
/-!
# Canonical longitudinal Ward contact from the actual boundary Maxwell flux

For a pure perturbation h^t_t=H the boundary lapse can be taken to be
N=1+εH/2. The asymptotic densitized flux in Schwarzschild radial gauge
is J^t=(ρ−επ_t)/N, J^x=N επ_x, in units where the Maxwell coupling and
r_h are one. This keeps the background charge normalization explicit
when passing from normalized EJL fields to the laboratory source.
It cancels the apparent contact in the reduced two-channel determinant.
-/
noncomputable section
open Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
namespace Ward
open Collision

def lapse (H e:ℂ):ℂ:=1+e*H/2
def charge (ρ j H e:ℂ):ℂ:=(ρ-e*j)/lapse H e
def current (x H e:ℂ):ℂ:=lapse H e*(e*x)

theorem measured (ρ j x H:ℂ):
    HasDerivAt (charge ρ j H) (-j-ρ*H/2) 0 ∧
    HasDerivAt (current x H) x 0:=by
  have L:HasDerivAt (lapse H) (H/2) 0:=by
    apply (((hasDerivAt_id' (0:ℂ)).mul_const H).div_const 2).const_add 1 |>.congr_deriv
    ring
  have l0:lapse H 0=1:=by simp [lapse]
  constructor
  · apply (((hasDerivAt_const (0:ℂ) ρ).fun_sub ((hasDerivAt_id' (0:ℂ)).mul_const j)).fun_div L (by simp [lapse])).congr_deriv
    rw [l0];ring
  · apply (L.fun_mul ((hasDerivAt_id' (0:ℂ)).mul_const x)).congr_deriv
    rw [l0];ring

theorem constraint {k ω K h ρ j x:ℂ} (q:k≠0) (kn:K≠0):
    k*x=ω*(-j-ρ*(-h/K)/2) ↔
      x= -(ω/k)*j+ρ*ω/(2*k*K)*h:=by
  constructor
  · intro e
    -- Solve before expanding the K-dependent energy source.
    field_simp [q,kn] at e ⊢;linear_combination (norm:=ring) e
  · intro e;rw [e];field_simp [q,kn];ring

/-- z=α Eₓ and the pair (β,γ) implements conserved spatial current
from π_t. In any common scale for density and both current components
the charge contact is fixed by β and the background ρ. -/
theorem laboratory_factors {q K:ℂ} (hq:q≠0) (hk:K≠0)
    (ω a ρ fac:ℂ):
    let β:= -fac*ω/q
    let γ:=fac*ρ*ω/(2*q*K)
    a*γ= -(a*β)*ρ/(2*K):=by
  dsimp only;field_simp [hk,hq] <;> ring

def energyUnits (α β γ:ℂ):Units:=⟨α,β,γ,1,0⟩

theorem contact_cancels {K ν ρ α β γ a:ℂ} (k:K≠0) (n:ν≠0)
    (density:ρ*ν=a) (ward:α*γ= -(α*β)*ρ/(2*K))
    (x:Traces) (C:ℂ):
    let N:=num x a K ν C
    reduced N (minor x a K) (energyUnits α β γ)=α*β*(K/6*normV x):=by
  dsimp [reduced,energyUnits,minor,num]
  rw [show α*(β*1*(K/6*normV x-2*a/3*dif x)+β*0*(av x-C*dif x)-
       1*γ*(4*K*ν/3*dif x))=
       α*β*(K/6*normV x-2*a/3*dif x)-(α*γ)*(4*K*ν/3*dif x) by ring,ward,←density]
  field_simp [k];ring

/-- The root-free laboratory response uses only X=αβ, hence needs no
branch choice for q even though k_* is imaginary. -/
def divisors (x:Traces) (K C X U c s:ℂ):ℂ × ℂ:=
  (c^2*(K/6*(C*dif x+av x))+s^2*U*X*(K/6*normV x),
   c^2*src x+s^2*U*X*(av x-C*dif x))

theorem canonical_energy {K ν ρ α β γ a:ℂ} (k:K≠0) (n:ν≠0)
    (density:ρ*ν=a) (ward:α*γ= -(α*β)*ρ/(2*K))
    (x:Traces) (C U c s:ℂ):
    let N:=num x a K ν C
    let F:=energyUnits α β γ
    rotated (calibrated N (src x) F) (reduced N (minor x a K) F) (src x) U c s=
      divisors x K C (α*β) U c s:=by
  dsimp only;rw [contact_cancels k n density ward];apply Prod.ext <;>
    dsimp [rotated,calibrated,energyUnits,num,divisors] <;> ring

end Ward
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
