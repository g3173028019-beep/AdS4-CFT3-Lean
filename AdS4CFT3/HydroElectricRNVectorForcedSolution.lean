import AdS4CFT3.HydroElectricRNVectorForcedCurvature
import AdS4CFT3.HydroElectricRNVectorThermodynamicForce
import AdS4CFT3.HydroElectricRNScalarCutoffGeometry
/-!
# The genuinely forced first-order vector solution

The Weyl acceleration shift rA is part of the physical ingoing metric.
It contributes to the Maxwell readout and to the Einstein equation;
dropping it gives the wrong incoherent conductivity. The regular
isobaric radial profile itself is unchanged, but its forcing becomes
ν+2nA. The independent radial equation supplies precisely Euler's law.
-/
noncomputable section
set_option maxHeartbeats 370000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven
open Physical

def drive (q h ν A:ℝ):ℝ:=ν+2*number q h*A
def metric (q h ν A r:ℝ):ℝ:=r*A+component q h (drive q h ν A) r
def gauge (q h ν A:ℝ):ℝ→ℝ:=potential q h (drive q h ν A)
def equilibrium (q h:ℝ):ℝ→ℝ:=Scalar.lapse (m0 q h) (number q h)

theorem lapse_match {r:ℝ} (rp:0<r) (q h:ℝ):
    equilibrium q h r=Equation.background (q^2) h r:=by
  unfold equilibrium Scalar.lapse m0 number Equation.background Tensor.black
  field_simp [rp.ne'] <;>ring

theorem metric_jets {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h<r) (ν A:ℝ):
    deriv (metric q h ν A) r=A+drive q h ν A*deriv (H q h) r ∧
    deriv (deriv (metric q h ν A)) r=drive q h ν A*deriv (deriv (H q h)) r := by
  let d:=drive q h ν A
  have F (x:ℝ) (hx:h<x):HasDerivAt (metric q h ν A) (A+d*deriv (H q h) x) x:=by
    have D:HasDerivAt (H q h) (deriv (H q h) x) x:=(metric_derivative hot hp hx.le).differentiableAt.hasDerivAt
    apply (((hasDerivAt_id' x).mul_const A).fun_add (D.const_mul d)).congr_deriv;ring
  refine ⟨(F r hr).deriv,?_⟩
  have dd:=(((twice_metric hot hp hr).hasDerivAt.const_mul d).const_add A)
  have e:deriv (metric q h ν A)=ᶠ[𝓝 r]fun x=>A+d*deriv (H q h) x:=by
    filter_upwards [Ioi_mem_nhds hr] with x hx;exact (F x hx).deriv
  exact (dd.congr_of_eventuallyEq e).deriv

theorem general_einstein {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h<r) (p ν A E:ℝ):
    let U:=equilibrium q h;let m:=m0 q h;let n:=number q h
    let F:=projection r (U r) (deriv U r) (deriv (deriv U) r) n p ν A E
      (metric q h ν A r) (deriv (metric q h ν A) r) (deriv (deriv (metric q h ν A)) r)
      (deriv (gauge q h ν A) r)
    HasDerivAt (fun e=>F 1 e+F 0 e/U r) 0 0 ∧
    HasDerivAt (F 0) (-(3*m*A+p-n*E)/(2*r^2)) 0 := by
  dsimp only;have rp:=hp.trans hr
  have un:equilibrium q h r≠0:=by rw [lapse_match rp];exact (Equation.exterior_positive hot hp hr).ne'
  obtain ⟨V,R⟩:=projected_derivatives rp.ne' un (deriv (equilibrium q h) r)
    (deriv (deriv (equilibrium q h)) r) (number q h) p ν A E
    (metric q h ν A r) (deriv (metric q h ν A) r) (deriv (deriv (metric q h ν A)) r)
    (deriv (gauge q h ν A) r)
  constructor
  · apply V.congr_deriv;apply div_eq_zero_iff.mpr;left
    rw [(metric_jets hot hp hr ν A).2];unfold gauge;rw [(actual_jets hot hp hr _).1]
    unfold metric component;linear_combination (norm:=ring) drive q h ν A*(einstein_residual hot hp hr)
  · apply R.congr_deriv;unfold equilibrium;rw [(Scalar.lapse_radial rp.ne' _ _).deriv]
    rw [Scalar.scaling_cancellation rp.ne'];unfold Scalar.chargeScale;field_simp [rp.ne'] <;>ring

theorem surface_current {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h<r) (ν A E:ℝ):
    let n:=number q h;let V:=gauge q h ν A
    HasDerivAt (fun e=> -Flux.incoming r (equilibrium q h r) n (ν+n*A-r*E)
      (metric q h ν A r) (deriv V r) e)
      (E-diffusion q h*drive q h ν A) 0:=by
  dsimp only;have rp:=hp.trans hr
  apply (Flux.maxwell_response rp ..).neg.congr_deriv
  unfold gauge;rw [(actual_jets hot hp hr _).1,lapse_match rp]
  have M:=constant_maxwell hot hp hr.le
  let U:=Equation.background (q^2) h r;let n:=number q h;let d:=drive q h ν A
  change -(U*(d*deriv (b q h) r)+n*metric q h ν A r/r^2+(ν+n*A-r*E)/r)=_
  calc _=E-d*(U*deriv (b q h) r+n*H q h r/r^2+1/r):=by
         unfold metric component d n drive;field_simp [rp.ne'] <;>ring
       _=E-diffusion q h*drive q h ν A:=by
         change E-d*(_+_+_)=_;rw [show U*deriv (b q h) r+n*H q h r/r^2+1/r=diffusion q h from M];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven
