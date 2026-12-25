import AdS4CFT3.DiskBlackBraneVariationalTransfer

/-!
# Exact polar-to-cylindrical momentum and force dictionary

The two canonical identities are obtained by differentiating the
already proved *finite* equality of the unexpanded proper area in
the two charts at independently variable height and slope. The
angular radial Jacobian is positive on the actual no-fold sector;
off-shell it is required only in a neighborhood of the point of
differentiation. The transverse factor Y−Z dY/dZ is explicitly
positive.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def meridianZ (R t u : ℝ) := R*exp u*t
def meridianY (R t u : ℝ) := R*exp u*sqrt (ang t)
def meridianV (R t u p : ℝ) := R*exp u*(ang t*p-t)/sqrt (ang t)

theorem coordinate_load (M R t u : ℝ) :
    M*(meridianZ R t u)^3=load (M*R^3) t u := by
  unfold meridianZ load
  rw [show 3*u=u+u+u by ring,exp_add,exp_add]; ring

theorem meridian_ratio {R t u p : ℝ} (hR : 0<R) (ht : t∈Ioo (0:ℝ) 1) (inc : 0<1+t*p) :
    meridianV R t u p/heightJac R u t p=cylinderSlope t p := by
  unfold meridianV heightJac cylinderSlope
  field_simp [hR.ne',(exp_pos _).ne',(sqrt_pos.mpr (ang_pos ht)).ne',inc.ne'] <;> ring

theorem transverse_factor {R t u p : ℝ} (ht : t∈Ioo (0:ℝ) 1) (inc : 0<1+t*p) :
    meridianY R t u-meridianZ R t u*cylinderSlope t p=R*exp u/(sqrt (ang t)*(1+t*p)) := by
  unfold meridianY meridianZ cylinderSlope
  field_simp [(sqrt_pos.mpr (ang_pos ht)).ne',inc.ne']
  rw [sq_sqrt (ang_pos ht).le]
  unfold ang; ring

theorem transverse_factor_pos {R t u p : ℝ} (hR : 0<R) (ht : t∈Ioo (0:ℝ) 1) (inc : 0<1+t*p) :
    0<meridianY R t u-meridianZ R t u*cylinderSlope t p := by
  rw [transverse_factor ht inc]; exact div_pos (mul_pos hR (exp_pos _)) (mul_pos (sqrt_pos.mpr (ang_pos ht)) inc)

theorem polar_momentum_dilation {M R t u p : ℝ} (hR : 0<R) (ht : t∈Ioo (0:ℝ) 1)
    (ext : load (M*R^3) t u<1) (inc : 0<1+t*p) :
    momentum t (load (M*R^3) t u) p = dilMomentum M (meridianZ R t u) (meridianY R t u) (cylinderSlope t p) := by
  let z := meridianZ R t u
  let y := meridianY R t u
  let J := heightJac R u t
  let V := meridianV R t u
  have hk : M*z^3<1 := (coordinate_load M R t u) ▸ ext
  have high : 0<J p := mul_pos (mul_pos hR (exp_pos _)) inc
  have DJ : HasDerivAt J z p := by
    apply ((((hasDerivAt_id' p).const_mul t).const_add 1).const_mul (R*exp u)).congr_deriv
    unfold z meridianZ; ring
  have DV : HasDerivAt V y p := by
    apply (((((hasDerivAt_id' p).const_mul (ang t)).sub_const t).const_mul (R*exp u)).div_const (sqrt (ang t))).congr_deriv
    unfold y meridianY
    field_simp [(sqrt_pos.mpr (ang_pos ht)).ne']; rw [sq_sqrt (ang_pos ht).le]
  have A := perspective_density_d hk high DJ DV
  have B : HasDerivAt (lagrangian t (load (M*R^3) t u)) (dilMomentum M z y (V p/J p)) p := by
    apply A.congr_of_eventuallyEq
    have C : ContinuousAt (fun q:ℝ=>1+t*q) p := continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    filter_upwards [C.eventually_const_lt inc] with q hq
    rw [show V q/J q=cylinderSlope t q from meridian_ratio hR ht hq]
    exact (cylinder_density_change hR ht ext hq).symm
  have X := (lagrangian_slope ht ext p).unique B
  rwa [show V p/J p=cylinderSlope t p from meridian_ratio hR ht inc] at X

theorem polar_force_dilation {M R t u p : ℝ} (hR : 0<R) (ht : t∈Ioo (0:ℝ) 1)
    (ext : load (M*R^3) t u<1) (inc : 0<1+t*p) :
    force t (load (M*R^3) t u) p = dilForce M (meridianZ R t u) (meridianY R t u)
      (cylinderSlope t p) (heightJac R u t p) := by
  let Z := meridianZ R t
  let Y := meridianY R t
  let J (v : ℝ) := heightJac R v t p
  have E := (hasDerivAt_exp u).const_mul R
  have DZ : HasDerivAt Z (Z u) u := E.mul_const t
  have DY : HasDerivAt Y (Y u) u := E.mul_const (sqrt (ang t))
  have DJ : HasDerivAt J (J u) u := E.mul_const (1+t*p)
  have mp : 0<Z u := mul_pos (mul_pos hR (exp_pos _)) ht.1
  have hk : M*(Z u)^3<1 := (coordinate_load M R t u) ▸ ext
  have A := scale_density_d (cylinderSlope t p) mp hk DZ DY DJ
  have B : HasDerivAt (fun v=>lagrangian t (load (M*R^3) t v) p)
      (dilForce M (Z u) (Y u) (cylinderSlope t p) (J u)) u := by
    apply A.congr_of_eventuallyEq
    filter_upwards [(dload (M*R^3) t u).continuousAt.eventually_lt_const ext] with v hv
    exact (cylinder_density_change hR ht hv inc).symm
  exact (lagrangian_height ht ext p).unique B

#print axioms polar_momentum_dilation
#print axioms polar_force_dilation
end AdS4CFT3.DiskThermal.BlackBrane
