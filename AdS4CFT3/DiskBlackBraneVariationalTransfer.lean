import AdS4CFT3.DiskBlackBraneCylinderEuler

/-!
# Covariance of the meridional variational equation

Along a parametrized physical meridian Z(x),Y(x), write J=Z′ and
S=Y′/J. Let C=Y Z⁻²√(A+S²), the fixed-depth area density, and
B=∂ₛC. Two derivatives of its homogeneous velocity extension give
the polar momentum ZC+(Y−ZS)B and force J(C+Z∂zC+Y∂YC).
Differentiating the first identity along the curve cancels every
term proportional to S′. When Y−ZS is nonzero the remaining
equation is *exactly* dB/dx=J ∂YC. No cylindrical equation of
motion is assumed.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def depthZForce (M z y s : ℝ) :=
  y*radialMetricPrime M z/(2*z^2*depthRoot M z s)-2*y*depthRoot M z s/z^3

theorem cylinder_density_path {M x j v w : ℝ} {Z Y S : ℝ→ℝ}
    (hz : 0<Z x) (ext : M*(Z x)^3<1) (D : HasDerivAt Z j x)
    (K : HasDerivAt Y v x) (H : HasDerivAt S w x) :
    HasDerivAt (fun t=>cylinderDensity M (Z t) (Y t) (S t))
      (j*depthZForce M (Z x) (Y x) (S x)+v*depthSource M (Z x) (S x)+w*depthMomentum M (Z x) (Y x) (S x)) x := by
  have Q := (((radialMetric_d ext).comp x D).fun_add (H.fun_pow 2)).sqrt
    (add_pos_of_pos_of_nonneg (radialMetric_pos ext) (sq_nonneg _)).ne'
  apply ((K.fun_div (D.fun_pow 2) (pow_ne_zero 2 hz.ne')).fun_mul Q).congr_deriv
  unfold depthZForce depthSource depthMomentum depthRoot
  simp only [Function.comp_apply]
  field_simp [hz.ne',(depthRoot_pos ext (S x)).ne', (sqrt_pos.mpr (add_pos_of_pos_of_nonneg (radialMetric_pos ext) (sq_nonneg (S x)))).ne'] <;> ring

theorem depth_momentum_differentiable {M x j v w : ℝ} {Z Y S : ℝ→ℝ}
    (hz : 0<Z x) (ext : M*(Z x)^3<1) (D : HasDerivAt Z j x)
    (K : HasDerivAt Y v x) (H : HasDerivAt S w x) :
    DifferentiableAt ℝ (fun t=>depthMomentum M (Z t) (Y t) (S t)) x := by
  have Q := (((radialMetric_d ext).comp x D).fun_add (H.fun_pow 2)).sqrt
    (add_pos_of_pos_of_nonneg (radialMetric_pos ext) (sq_nonneg _)).ne'
  exact ((K.fun_mul H).fun_div ((D.fun_pow 2).fun_mul Q) (mul_pos (sq_pos_of_pos hz) (depthRoot_pos ext _)).ne').differentiableAt

def dilMomentum (M z y s : ℝ) := z*cylinderDensity M z y s+(y-z*s)*depthMomentum M z y s
def dilForce (M z y s j : ℝ) := j*(cylinderDensity M z y s+z*depthZForce M z y s+y*depthSource M z s)

/-- Differentiation with respect to log-scale: Z,Y,J change in their
own proportion, while the fixed-depth slope remains unchanged. -/
theorem scale_density_d {M x : ℝ} {Z Y J : ℝ→ℝ} (s : ℝ)
    (hz : 0<Z x) (ext : M*(Z x)^3<1) (DZ : HasDerivAt Z (Z x) x)
    (DY : HasDerivAt Y (Y x) x) (DJ : HasDerivAt J (J x) x) :
    HasDerivAt (fun q=>cylinderDensity M (Z q) (Y q) s*J q) (dilForce M (Z x) (Y x) s (J x)) x := by
  apply ((cylinder_density_path hz ext DZ DY (hasDerivAt_const x s)).fun_mul DJ).congr_deriv
  unfold dilForce; ring

/-- Velocity perspective: fixed Z,Y and varying J,V=Y′, with
∂pJ=Z and ∂pV=Y. This yields the canonical transformation without
expanding or squaring roots. -/
theorem perspective_density_d {M x z y : ℝ} {J V : ℝ→ℝ}
    (ext : M*z^3<1) (jp : 0<J x) (DJ : HasDerivAt J z x) (DV : HasDerivAt V y x) :
    HasDerivAt (fun p=>cylinderDensity M z y (V p/J p)*J p)
      (dilMomentum M z y (V x/J x)) x := by
  apply (((depthDensity_velocity (ρ:=y) ext).comp x (DV.fun_div DJ jp.ne')).fun_mul DJ).congr_deriv
  unfold dilMomentum
  simp only [Function.comp_apply]
  field_simp [jp.ne'] <;> ring

theorem transfer_cylinder_stationarity {M x j w : ℝ} {Z Y S : ℝ→ℝ}
    (hz : 0<Z x) (ext : M*(Z x)^3<1) (DZ : HasDerivAt Z j x)
    (DY : HasDerivAt Y (S x*j) x) (DS : HasDerivAt S w x)
    (transverse : Y x-Z x*S x≠0)
    (stationary : HasDerivAt (fun t=>dilMomentum M (Z t) (Y t) (S t))
      (dilForce M (Z x) (Y x) (S x) j) x) :
    HasDerivAt (fun t=>depthMomentum M (Z t) (Y t) (S t))
      (j*depthSource M (Z x) (S x)) x := by
  let B (t : ℝ) := depthMomentum M (Z t) (Y t) (S t)
  have DB : HasDerivAt B (deriv B x) x := (depth_momentum_differentiable hz ext DZ DY DS).hasDerivAt
  have DC := cylinder_density_path hz ext DZ DY DS
  have all := (DZ.fun_mul DC).fun_add ((DY.fun_sub (DZ.fun_mul DS)).fun_mul DB)
  have eq := all.unique stationary
  apply DB.congr_deriv
  apply mul_left_cancel₀ transverse
  unfold dilForce at eq
  change _*(deriv B x)=_*(j*depthSource M (Z x) (S x))
  change _+_+(_*(B x)+(Y x-Z x*S x)*deriv B x)=_ at eq
  unfold B at *
  linear_combination eq

#print axioms transfer_cylinder_stationarity
end AdS4CFT3.DiskThermal.BlackBrane
