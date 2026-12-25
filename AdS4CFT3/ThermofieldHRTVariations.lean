import AdS4CFT3.ThermofieldHRTSmoothTip

/-!
# Both Euler–Lagrange equations of the Lorentzian HRT sheet

The EF Killing first integral alone does not formally state radial
stationarity. We differentiate the true degree-one area Lagrangian
and its Euler identity. On every regular radial segment conservation
of p_v forces d p_z/ds=∂L/∂z. At the symmetric moving tip the two
endpoint momenta have cancelling work in the actual Schwarzschild
matching gauge (proved separately from the raw radial conservation).
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ThermofieldHRT

def lapseSlope (α z : ℝ) := -3*(1+α)*z^2+4*α*z^3
def pV (α z V Z : ℝ) := -energy α z V Z
def pZ (α z V Z : ℝ) := -V/(z^2*sqrt (radQ α z V Z))
def shapeForce (α z V Z : ℝ) := -2*sqrt (radQ α z V Z)/z^3-lapseSlope α z*V^2/(2*z^2*sqrt (radQ α z V Z))

theorem lapse_d (α z : ℝ) : HasDerivAt (lapse α) (lapseSlope α z) z := by
  apply ((((hasDerivAt_id' z).fun_pow 3).const_mul (1+α)).const_sub 1 |>.fun_add (((hasDerivAt_id' z).fun_pow 4).const_mul α)).congr_deriv
  unfold lapseSlope; ring

theorem homogeneous_actual {α z v k : ℝ} (Z : 0<z) (Q : 0<radQ α z v k) :
    areaRate α z v k=pV α z v k*v+pZ α z v k*k := by
  let W:=sqrt (radQ α z v k)
  have wp : 0<W := sqrt_pos.mpr Q
  have E : W^2= -lapse α z*v^2-2*v*k := sq_sqrt Q.le
  change W/z^2=(-((lapse α z*v+k)/(z^2*W)))*v+(-v/(z^2*W))*k
  field_simp [Z.ne',wp.ne']; linarith only [E]

theorem true_area_d {α s : ℝ} {z v k : ℝ→ℝ} {Z V K : ℝ}
    (dz : HasDerivAt z Z s) (dv : HasDerivAt v V s) (dk : HasDerivAt k K s)
    (zp : 0<z s) (qp : 0<radQ α (z s) (v s) (k s)) :
    HasDerivAt (fun h=>areaRate α (z h) (v h) (k h))
      (shapeForce α (z s) (v s) (k s)*Z+pV α (z s) (v s) (k s)*V+pZ α (z s) (v s) (k s)*K) s := by
  let Q:=radQ α (z s) (v s) (k s)
  let W:=sqrt Q
  have wp : 0<W := sqrt_pos.mpr qp
  have L := (lapse_d α (z s)).comp s dz
  have H : HasDerivAt (fun h=>radQ α (z h) (v h) (k h))
      (-(lapseSlope α (z s)*Z)*(v s)^2-2*lapse α (z s)*v s*V-2*(V*k s+v s*K)) s := by
    apply ((L.neg.fun_mul (dv.fun_pow 2)).fun_sub ((dv.const_mul 2).fun_mul dk)).congr_deriv
    simp only [Function.comp_apply,Pi.neg_apply]; ring
  apply ((H.sqrt qp.ne').fun_div (dz.fun_pow 2) (pow_ne_zero _ zp.ne')).congr_deriv
  unfold shapeForce pV pZ energy
  change ((-(lapseSlope α (z s)*Z)*(v s)^2-2*lapse α (z s)*v s*V-2*(V*k s+v s*K))/(2*W)*(z s)^2-
      W*(2*(z s)^(2-1)*Z))/((z s)^2)^2=_
  change _= (-2*W/(z s)^3-lapseSlope α (z s)*(v s)^2/(2*(z s)^2*W))*Z+
    (-((lapse α (z s)*v s+k s)/((z s)^2*W)))*V+(-v s/((z s)^2*W))*K
  field_simp [wp.ne',zp.ne']; ring

theorem missing_radial_equation {α s : ℝ} {z v k : ℝ→ℝ} {V K B : ℝ}
    (dz : HasDerivAt z (k s) s) (dv : HasDerivAt v V s) (dk : HasDerivAt k K s)
    (zp : 0<z s) (qp : 0<radQ α (z s) (v s) (k s)) (radial : k s≠0)
    (cyclic : HasDerivAt (fun h=>pV α (z h) (v h) (k h)) 0 s)
    (P : HasDerivAt (fun h=>pZ α (z h) (v h) (k h)) B s) :
    B=shapeForce α (z s) (v s) (k s) := by
  have H := true_area_d dz dv dk zp qp
  have Q : ContinuousAt (fun h=>radQ α (z h) (v h) (k h)) s := by
    have G:=((lapse_d α _).comp s dz).continuousAt
    exact (G.neg.mul (dv.continuousAt.pow 2)).sub ((continuousAt_const.mul dv.continuousAt).mul dk.continuousAt)
  have holds : (fun h=>areaRate α (z h) (v h) (k h)) =ᶠ[𝓝 s]
      (fun h=>pV α (z h) (v h) (k h)*v h+pZ α (z h) (v h) (k h)*k h) := by
    filter_upwards [dz.continuousAt.tendsto.eventually_const_lt zp,Q.tendsto.eventually_const_lt qp] with h Z Q
    exact homogeneous_actual Z Q
  have K2 := ((cyclic.fun_mul dv).fun_add (P.fun_mul dk)).congr_of_eventuallyEq holds
  have E:=H.unique K2
  apply (mul_left_inj' radial).mp
  linarith only [E]

#print axioms true_area_d
#print axioms missing_radial_equation
end AdS4CFT3.ThermofieldHRT
