import AdS4CFT3.TwistedABJMLocalGaugeLifts
import AdS4CFT3.TwistedABJMPhysicalRamondLifts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
/-! # Genuine analytic half lifts and their microscopic log response

For a nonzero base Cartan root x, choose a square root p.
The local lift p·exp(log(x(t)/x)/2) has derivative p w/2
when the true holonomy path has derivative x w. This uses
a logarithm near the unit ratio, avoiding a global branch
cut assertion at arbitrary x.

The same construction for all four chemical fugacities
produces actual local physical half lifts. If Y(t) remains
balanced, the half-lift product squares to one, and
continuity near the base product −1 excludes +1. Thus the
local standard physical lift remains valid and its log
velocity is half the original chemical log velocity,
without silently changing the Ramond branch. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

theorem local_gauge_lift_path_log_derivative {f:ℂ→ℂ}{r p v:ℂ}
    (F:f 0=r)(nr:r≠0)(D:HasDerivAt f (r*v) 0):
    HasDerivAt (fun t=>localGaugeLift p r (f t)) (p*(v/2)) 0:=by
  have C:HasDerivAt (fun t=>f t/r) v 0:=by
    apply (D.div_const r).congr_deriv
    field_simp [nr]
  have R0:f 0/r=1:=by rw [F,div_self nr]
  have E:=(((C.clog (by rw [R0];exact Complex.one_mem_slitPlane)).div_const 2).cexp).const_mul p
  apply E.congr_deriv
  rw [R0,Complex.log_one,zero_div,Complex.exp_zero,div_one,one_mul]

def localPhysicalChemicalHalfLift(H Y:Flavors)(Yt:ℂ→Flavors)(t:ℂ):Flavors:=
  fun a=>localGaugeLift (H a) (Y a) (Yt t a)

theorem local_physical_chemical_lift_at_base {Y H:Flavors}{Yt:ℂ→Flavors}
    (Y0:Yt 0=Y)(ny:∀a,Y a≠0):
    localPhysicalChemicalHalfLift H Y Yt 0=H:=by
  funext a
  unfold localPhysicalChemicalHalfLift
  rw [Y0,localGaugeLift_at_base (ny a)]

theorem local_physical_chemical_lift_response {Y H h:Flavors}{Yt:ℂ→Flavors}
    (Y0:Yt 0=Y)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)(a:Fin 4):
    HasDerivAt (fun t=>localPhysicalChemicalHalfLift H Y Yt t a) (H a*(h a/2)) 0:=
  local_gauge_lift_path_log_derivative (congrFun Y0 a) (ny a) (D a)

theorem local_physical_chemical_half_lift_eventual {Y H h:Flavors}{Yt:ℂ→Flavors}
    (Y0:Yt 0=Y)(ny:∀a,Y a≠0)(L:PhysicalHalfLift Y H)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (B:∀ᶠt:ℂ in 𝓝 0,balanced (Yt t)):
    ∀ᶠt:ℂ in 𝓝 0,PhysicalHalfLift (Yt t) (localPhysicalChemicalHalfLift H Y Yt t):=by
  let T:=localPhysicalChemicalHalfLift H Y Yt
  have nonzero:∀ᶠt:ℂ in 𝓝 0,∀a:Fin 4,Yt t a≠0:=by
    apply Filter.eventually_all.mpr
    intro a
    exact (D a).continuousAt.eventually_ne (by rw [Y0];exact ny a)
  have T0:T 0=H:=local_physical_chemical_lift_at_base Y0 ny
  have V(a:Fin 4):ContinuousAt (fun t=>T t a) 0:=
    (local_physical_chemical_lift_response (H:=H) Y0 ny D a).continuousAt
  have F:ContinuousAt (fun t=>∏a:Fin 4,T t a) 0:=by
    simp only [Fin.prod_univ_four]
    exact (((V 0).mul (V 1)).mul (V 2)).mul (V 3)
  have E:∀ᶠt:ℂ in 𝓝 0,(∏a:Fin 4,T t a)≠1:=
    F.eventually_ne (by rw [T0,L.2];norm_num)
  filter_upwards [B,nonzero,E] with t Bt nz En
  have squares(a:Fin 4):T t a^2=Yt t a:=
    localGaugeLift_square (L.1 a) (ny a) (nz a)
  have Prod:(∏a:Fin 4,T t a)^2=1:=by
    rw [←prod_pow]
    simpa only [squares,balanced] using Bt
  exact ⟨squares,(sq_eq_one_iff.mp Prod).resolve_left En⟩

#print axioms local_gauge_lift_path_log_derivative
#print axioms local_physical_chemical_half_lift_eventual
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
