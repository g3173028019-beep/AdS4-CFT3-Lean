import AdS4CFT3.DiskQESAngularExactWeakAreaDirectionalDensity

/-!
# Exact nonpolynomial local area Hessian, positive even at finite slope
On an actual physical line u+s v the exact square-root
area second derivative is
(|v|²+t²|u∧v|²)/(1+t²|u+s v|²)^(3/2).
The positive numerator is the two-component determinant
identity for the true weighted radial/angular gradient.
Its upper bound by |v|² is crucial for differentiation
under the actual disk integral; its lower bound is the
exact finite-slope ellipticity constant.
-/
noncomputable section
open Real Set Filter
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualAreaLineHessian (t r a v w s : ℝ):ℝ :=
  (v^2+w^2+t^2*((r+s*v)*w-(a+s*w)*v)^2)/
    (sqrt (1+t^2*((r+s*v)^2+(a+s*w)^2)))^3

theorem actual_area_line_force_derivative (t r a v w s : ℝ):
    HasDerivAt (actualAreaLineForce t r a v w) (actualAreaLineHessian t r a v w s) s := by
  let p:=r+s*v
  let q:=a+s*w
  let z:=sqrt (1+t^2*(p^2+q^2))
  have P:0<1+t^2*(p^2+q^2):=by positivity
  have Z:0<z:=sqrt_pos.mpr P
  have R:HasDerivAt (fun x:ℝ=>r+x*v) v s:=by simpa using ((hasDerivAt_id s).mul_const v).const_add r
  have U:HasDerivAt (fun x:ℝ=>a+x*w) w s:=by simpa using ((hasDerivAt_id s).mul_const w).const_add a
  have D:=((((R.pow 2).add (U.pow 2)).const_mul (t^2)).const_add 1).sqrt P.ne'
  have J:HasDerivAt (fun x:ℝ=>sqrt (1+t^2*((r+x*v)^2+(a+x*w)^2))) (t^2*(p*v+q*w)/z) s:=by
    apply D.congr_deriv
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
    change t^2*(2*p*v+2*q*w)/(2*z)=_
    field_simp [Z.ne'] <;>ring
  have N:=((R.mul_const v).add (U.mul_const w))
  unfold actualAreaLineForce
  apply (N.div J Z.ne').congr_deriv
  unfold actualAreaLineHessian
  change ((v*v+w*w)*z-(p*v+q*w)*(t^2*(p*v+q*w)/z))/z^2=
    (v^2+w^2+t^2*(p*w-q*v)^2)/z^3
  have E:z^2=1+t^2*(p^2+q^2):=sq_sqrt P.le
  field_simp [Z.ne']
  linear_combination (v^2+w^2)*E

theorem actual_area_line_hessian_nonneg (t r a v w s : ℝ):0≤actualAreaLineHessian t r a v w s := by
  unfold actualAreaLineHessian
  positivity

theorem actual_area_line_hessian_lower (t r a v w s : ℝ):
    (v^2+w^2)/(sqrt (1+t^2*((r+s*v)^2+(a+s*w)^2)))^3≤actualAreaLineHessian t r a v w s := by
  unfold actualAreaLineHessian
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem actual_area_line_hessian_upper (t r a v w s : ℝ):
    actualAreaLineHessian t r a v w s≤v^2+w^2 := by
  let p:=r+s*v
  let q:=a+s*w
  let z:=sqrt (1+t^2*(p^2+q^2))
  have P:0<1+t^2*(p^2+q^2):=by positivity
  have Z:0<z:=sqrt_pos.mpr P
  have Z1:1≤z:=by
    unfold z
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right (show 0≤t^2*(p^2+q^2) by positivity))
  have E:z^2=1+t^2*(p^2+q^2):=sq_sqrt P.le
  have C:(p*w-q*v)^2≤(p^2+q^2)*(v^2+w^2):=by nlinarith only [sq_nonneg (p*v+q*w)]
  have L:=mul_le_mul_of_nonneg_left C (sq_nonneg t)
  have K:v^2+w^2+t^2*(p*w-q*v)^2≤z^2*(v^2+w^2):=by rw [E];nlinarith only [L]
  have U:z^2*(v^2+w^2)≤(v^2+w^2)*z^3:=by
    nlinarith only [mul_nonneg (sub_nonneg.mpr Z1) (mul_nonneg (sq_nonneg z) (by positivity : 0≤v^2+w^2))]
  unfold actualAreaLineHessian
  exact (div_le_iff₀ (pow_pos Z _)).mpr (K.trans U)

#print axioms actual_area_line_force_derivative
#print axioms actual_area_line_hessian_upper
end AdS4CFT3.DiskQES.Angular
