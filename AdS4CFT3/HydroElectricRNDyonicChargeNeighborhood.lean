import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
/-!
# Varying the total dyonic charge without moving the horizon

The collision charge a₀=3/5 is not a free parameter in the earlier
normal form. Here (v,η,z) are honest coordinates on total squared charge,
the squared discriminant of the EJL master roots, and ingoing frequency.
The true chaos section is η=(3−5a)²/4, not η=0 at all a. The radial
equation is pulled back to the already solved seed at a₀ using g₀/gₐ;
the factor 1−u cancels before ever dividing at the future horizon.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChargeVariation

abbrev Parameters:=ℂ × (ℂ × ℂ)
def a0:ℂ:=3/5
def charge (p:Parameters):ℂ:=a0+p.1
def center (a:ℂ):ℂ:=3*(1+a)/2
def chi (a:ℂ):ℂ:=3-a
def mom (p:Parameters):ℂ:=(p.2.1-center (charge p)^2)/(4*charge p)
def freq (p:Parameters):ℂ:=chi (charge p)/2+p.2.2
def split (a:ℂ):ℂ:=(3-5*a)/2
def chaos (v:ℂ):Parameters:=(v,(split (a0+v)^2,0))
def g (a u:ℂ):ℂ:=1+u+u^2-a*u^3
def lapse (a u:ℂ):ℂ:=(1-u)*g a u
def ds (a u:ℂ):ℂ:= -3*(1+a)*u^2+4*a*u^3
def pot (p:Parameters) (t u:ℂ):ℂ:=mom p-(center (charge p)+t)*u+4*charge p*u^2
def xratio (p:Parameters) (u:ℂ):ℂ:=g a0 u/g (charge p) u
def drift (p:Parameters) (u:ℂ):ℂ:=
  ds a0 u-chi a0-xratio p u*(ds (charge p) u-2*freq p)
def drive (p:Parameters) (u beta:ℂ):ℂ:=
  xratio p u*pot p 0 u-pot 0 0 u+drift p u*beta
def mixing (p:Parameters) (u:ℂ):ℂ:= -xratio p u*u

theorem coordinates {p:Parameters} (charged:charge p≠0) {t:ℂ} (sheet:t^2=p.2.1):
    (center (charge p)+t)^2=
      3*(1+charge p)*(center (charge p)+t)+4*charge p*mom p:=by
  unfold mom center;rw [←sheet];field_simp [charged] <;>ring

theorem chaos_section (v:ℂ) (n:a0+v≠0):
    charge (chaos v)=a0+v ∧ mom (chaos v)= -chi (a0+v) ∧
    freq (chaos v)=chi (a0+v)/2 ∧ center (a0+v)+split (a0+v)=chi (a0+v) ∧
    center (a0+v)-split (a0+v)=4*(a0+v):=by
  refine ⟨rfl,?_,by simp [freq,chaos,charge],?_,?_⟩
  · unfold mom chaos charge;dsimp only;unfold center split chi
    field_simp [n] <;>ring
  · unfold center split chi;ring
  · unfold center split;ring

theorem nonmoving_tip (p:Parameters) (u:ℂ) (nz:g (charge p) u≠0):
    xratio p u*lapse (charge p) u=lapse a0 u:=by
  unfold xratio lapse;field_simp [nz]

theorem central_kernel (u beta:ℂ) (nz:g a0 u≠0):
    xratio 0 u=1 ∧ drift 0 u=0 ∧ drive 0 u beta=0 ∧ mixing 0 u= -u:=by
  have E:charge 0=a0:=by change a0+0=a0;ring
  have F:freq 0=chi a0/2:=by change chi (charge 0)/2+0=_;rw [E,add_zero]
  have X:xratio 0 u=1:=by rw [xratio,E,div_self nz]
  have D:drift 0 u=0:=by rw [drift,X,E,F];ring
  exact ⟨X,D,by rw [drive,X,D];ring,by rw [mixing,X];ring⟩

/-- Algebraic difference between the physical strong equation and the
fixed seed kernel. This is an equivalence for each point, in the true
differential variables R=X, P=X′, P′. It assumes only the displayed
unperturbed seed equation for its logarithmic derivative. -/
theorem common_kernel {p:Parameters} {t u β βp R P Pp:ℂ}
    (regular:g (charge p) u≠0) (base:g a0 u≠0)
    (seed:lapse a0 u*(βp+β^2)+(ds a0 u-chi a0)*β-pot 0 0 u=0):
    (lapse (charge p) u*(Pp+2*β*P+(βp+β^2)*R)+
        (ds (charge p) u-2*freq p)*(P+β*R)-pot p t u*R=0) ↔
    (lapse a0 u*Pp+(ds a0 u-chi a0+2*lapse a0 u*β)*P=
        (drive p u β+t*mixing p u)*R+drift p u*P):=by
  have X:xratio p u≠0:=div_ne_zero base regular
  have L:=nonmoving_tip p u regular
  have V:pot p t u=pot p 0 u-t*u:=by unfold pot;ring
  have identity:xratio p u*(lapse (charge p) u*(Pp+2*β*P+(βp+β^2)*R)+
       (ds (charge p) u-2*freq p)*(P+β*R)-pot p t u*R)=
    lapse a0 u*Pp+(ds a0 u-chi a0+2*lapse a0 u*β)*P-
        ((drive p u β+t*mixing p u)*R+drift p u*P):=by
    rw [V];unfold drive drift mixing
    linear_combination (norm:=ring) (Pp+2*β*P+(βp+β^2)*R)*L+R*seed
  constructor
  · intro H;apply sub_eq_zero.mp;rw [←identity,H,mul_zero]
  · intro H;exact (mul_eq_zero.mp (identity.trans (sub_eq_zero.mpr H))).resolve_left X

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChargeVariation
