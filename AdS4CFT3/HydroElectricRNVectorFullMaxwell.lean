import AdS4CFT3.HydroElectricRNVectorForcedSolution
import AdS4CFT3.HydroElectricRNMaxwellConstraint
/-!
# The true first-gradient vector flux satisfies the Maxwell divergence

For the fully boosted ideal RN seed every doubly tangential component
of its field strength with raised indices vanishes identically. Thus no
hidden time derivative of a boosted electric field is omitted when the
first-gradient vector equation is integrated radially. Derivatives of
first-gradient boundary data themselves are of higher gradient order.
-/
noncomputable section
set_option maxHeartbeats 295000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven
open Physical Constraint.Maxwell

def tangentFlux (r n:ℝ) (u:Bd→ℝ) (i j:Bd):ℝ:=
  r^2*∑k,(u i*(project u j k/r^2)*(-n/r^2*down u k)+
    (project u i k/r^2)*u j*(n/r^2*down u k))

theorem all_tangent_zero (r n:ℝ) {u:Bd→ℝ} (unit:normU u= -1) (i j:Bd):
    tangentFlux r n u i j=0:=by
  unfold tangentFlux
  have eq (k:Bd):u i*(project u j k/r^2)*(-n/r^2*down u k)+
      project u i k/r^2*u j*(n/r^2*down u k)=
      (-u i*n/r^4)*(project u j k*down u k)+(u j*n/r^4)*(project u i k*down u k):=by ring
  simp_rw [eq];rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    annihilates unit j,annihilates unit i];ring

theorem genuine_tangent_derivative (r t:ℝ) (n:ℝ→ℝ) (u:ℝ→Bd→ℝ) (unit:∀s,normU (u s)= -1) (i j:Bd):
    HasDerivAt (fun s=>tangentFlux r (n s) (u s) i j) 0 t:=by
  apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
  filter_upwards with s;exact all_tangent_zero r _ (unit s) i j

def currentProfile (q h ν A E r:ℝ):ℝ:=
  deriv (fun e=> -Flux.incoming r (equilibrium q h r) (number q h) (ν+number q h*A-r*E)
      (metric q h ν A r) (deriv (gauge q h ν A) r) e) 0

theorem radial_divergence {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h<r) (ν A E:ℝ):
    HasDerivAt (currentProfile q h ν A E) 0 r:=by
  apply (hasDerivAt_const r (E-diffusion q h*drive q h ν A)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx;exact (surface_current hot hp hx ν A E).deriv

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven
