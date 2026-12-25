import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! # Continuous local square-root holonomy lifts at every nonzero limit
A square root at the base root is chosen by the complex fundamental
theorem of algebra. For any nearby nonzero holonomy, exponentiate
half the principal logarithm of its ratio to the base. This ratio
is near one, so the logarithm is continuous even if the original
holonomy lies on the negative-real logarithm cut. The resulting
square-root lift is exactly correct and tends to the chosen base. -/
noncomputable section
open scoped Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter

def localGaugeLift(baseRoot baseHolonomy z:ℂ):ℂ:=
  baseRoot*Complex.exp (Complex.log (z/baseHolonomy)/2)

theorem exists_complex_square_root(x:ℂ):∃a:ℂ,a^2=x:=by
  exact IsAlgClosed.exists_pow_nat_eq x (n:=2) (by decide)

theorem localGaugeLift_at_base {a r:ℂ}(nr:r≠0):
    localGaugeLift a r r=a:=by simp [localGaugeLift,nr]

theorem localGaugeLift_square {a r z:ℂ}(H:a^2=r)(nr:r≠0)(nz:z≠0):
    (localGaugeLift a r z)^2=z:=by
  unfold localGaugeLift
  rw [mul_pow,H,←Complex.exp_natCast_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show 2*(Complex.log (z/r)/2)=Complex.log (z/r) by ring,
    Complex.exp_log (div_ne_zero nz nr)]
  field_simp [nr]

theorem localGaugeLift_continuousAt (a r:ℂ)(nr:r≠0):
    ContinuousAt (localGaugeLift a r) r:=by
  have C:ContinuousAt (fun z:ℂ=>z/r) r:=by fun_prop
  have H:r/r∈Complex.slitPlane:=by rw [div_self nr];exact Complex.one_mem_slitPlane
  unfold localGaugeLift
  exact continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp ((C.clog H).div_const 2))

theorem localGaugeLift_tendsto {ι:Type*}{F:Filter ι}{z:ι→ℂ}{r:ℂ}
    (a:ℂ)(nr:r≠0)(T:Tendsto z F (𝓝 r)):
    Tendsto (fun t=>localGaugeLift a r (z t)) F (𝓝 a):=by
  have C:=(localGaugeLift_continuousAt a r nr).tendsto.comp T
  rw [localGaugeLift_at_base nr] at C
  exact C

#print axioms localGaugeLift_square
#print axioms localGaugeLift_tendsto
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
