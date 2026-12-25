import AdS4CFT3.MellinProtectedDbarPositiveRadial
import Mathlib.Analysis.Convolution
/-!
# Derive the six Γ factors of the positive D̄ representation

For logarithmic U=e^u,V=e^v, the optimized positive Witten/Feynman
parameter is κ(t,v)=σ(−t)σ(t−v). This is
w(1−w)/(V+(1−V)w) with w=σ(t), not an inferred contour correction.
The real Mellin weights below range over an open strip 0<y<x<min(a,b).
All decompositions are literal integrals of positive Euler profiles.
This establishes the Mellin transform on that strip; it is not being
used as a finite-moment argument for continuation to a general CFT.
-/
namespace AdS4CFT3.MellinProtectedDbarRealMellin
open Real MeasureTheory Set
open MellinContactPhysicalBetaProfile (h h_int mass)
open MellinProtectedDbarPositiveRadial (original)
noncomputable section

def κ (t v:ℝ):=sigmoid (-t)*sigmoid (t-v)
theorem positive (t v:ℝ):0<κ t v:=mul_pos (sigmoid_pos _) (sigmoid_pos _)

theorem tilt (a x t:ℝ):
    exp (-x*t)*(sigmoid t)^a=h (a-x) x t:=by
  have H:=sigmoid_mul_rexp_neg t
  rw [sigmoid_neg] at H
  unfold h
  rw [←H,mul_rpow (sigmoid_pos _).le (exp_pos _).le,←exp_mul]
  rw [show -t*x= -x*t by ring,←mul_assoc,←rpow_add (sigmoid_pos _),sub_add_cancel]
  ring

theorem product (a b x u t:ℝ):
    exp (-x*u)*((sigmoid t)^a*(sigmoid (u-t))^b)=
        h (a-x) x t*h (b-x) x (u-t):=by
  rw [←tilt,←tilt,show -x*u= -x*t+ -x*(u-t) by ring,exp_add];ring

theorem radial {a b x:ℝ} (hx:0<x) (ha:x<a) (hb:x<b):
    (∫u:ℝ,exp (-x*u)*original a b (exp u))=
        Gamma (a-x)*Gamma (b-x)*Gamma x^2:=by
  let A:=h (a-x) x
  let B:=h (b-x) x
  have conv:=integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
    (h_int (sub_pos.mpr ha) hx) (h_int (sub_pos.mpr hb) hx)
  change (∫u:ℝ,(∫t:ℝ,A t*B (u-t)))=(∫t:ℝ,A t)*(∫t:ℝ,B t) at conv
  have E (u:ℝ):exp (-x*u)*original a b (exp u)=Gamma a*Gamma b*(∫t,A t*B (u-t)):=by
    unfold original;rw [log_exp]
    dsimp only [A,B]
    rw [show exp (-x*u)*(Gamma a*Gamma b*(∫t:ℝ,(sigmoid t)^a*(sigmoid (u-t))^b))=
      Gamma a*Gamma b*(exp (-x*u)*(∫t:ℝ,(sigmoid t)^a*(sigmoid (u-t))^b)) by ring,
      ←integral_const_mul]
    simp_rw [product]
  simp_rw [E,integral_const_mul,conv]
  unfold A B
  rw [mass (sub_pos.mpr ha) hx,mass (sub_pos.mpr hb) hx,sub_add_cancel,sub_add_cancel]
  have A0:Gamma a≠0:=(Gamma_pos_of_pos (lt_trans hx ha)).ne'
  have B0:Gamma b≠0:=(Gamma_pos_of_pos (lt_trans hx hb)).ne'
  field_simp <;> ring

theorem shifted_radial {a b x z:ℝ} (hx:0<x) (ha:x<a) (hb:x<b) (hz:0<z):
    (∫u:ℝ,exp (-x*u)*original a b (exp u*z))=
        z^x*(Gamma (a-x)*Gamma (b-x)*Gamma x^2):=by
  have E (u:ℝ):exp (-x*u)*original a b (exp u*z)=
    z^x*(exp (-x*(u+log z))*original a b (exp (u+log z))):=by
    rw [exp_add,exp_log hz,rpow_def_of_pos hz,←mul_assoc,←exp_add]
    congr 2;ring
  simp_rw [E,integral_const_mul]
  rw [integral_add_right_eq_self (fun q:ℝ=>exp (-x*q)*original a b (exp q)) (log z),radial hx ha hb]

theorem shape_tilt (x y t v:ℝ):
    exp (y*v)*(κ t v)^x=h (x-y) y (-t)*h (x-y) y (t-v):=by
  rw [κ,mul_rpow (sigmoid_pos _).le (sigmoid_pos _).le,←tilt,←tilt,
    show y*v= -y*(-t)+ -y*(t-v) by ring,exp_add];ring

/-- Both angular beta factors are distinct from the radial Γ factors. -/
theorem angular {x y:ℝ} (hy:0<y) (hx:y<x):
    (∫t:ℝ,(∫v:ℝ,exp (y*v)*(κ t v)^x))=(Gamma (x-y)*Gamma y/Gamma x)^2:=by
  simp_rw [shape_tilt,integral_const_mul]
  rw [show (fun t:ℝ=>h (x-y) y (-t)*(∫v:ℝ,h (x-y) y (t-v)))=
        (fun t:ℝ=>h (x-y) y (-t)*(∫v:ℝ,h (x-y) y v)) by
      funext t;rw [integral_sub_left_eq_self (h (x-y) y) volume t],
    integral_mul_const,integral_neg_eq_self,mass (sub_pos.mpr hx) hy,sub_add_cancel,sq]

/-- The bulk diagram in positive log-parameter coordinates, before
Mellin transformation. Standard normalized D̄ has no extra π prefactor
in this normalization. -/
def diagram (a b U V:ℝ):ℝ:=∫t:ℝ,original a b (U*κ t (log V))

/-- Actual positive-parametric double transform, with the two scale
integrals taken before the Schwinger parameter. The order is
explicit rather than an unproved swap of conditionally convergent
Barnes contours. -/
def parametricTransform (a b x y:ℝ):ℝ:=∫t:ℝ,(∫v:ℝ,exp (y*v)*
  (∫u:ℝ,exp (-x*u)*original a b (exp u*κ t v)))

theorem double_mellin {a b x y:ℝ} (hy:0<y) (hx:y<x) (ha:x<a) (hb:x<b):
    parametricTransform a b x y=
      Gamma (a-x)*Gamma (b-x)*Gamma y^2*Gamma (x-y)^2:=by
  have x0:0<x:=lt_trans hy hx
  unfold parametricTransform
  simp_rw [shifted_radial x0 ha hb (positive _ _),←mul_assoc,integral_mul_const]
  rw [angular hy hx]
  have G:Gamma x≠0:=(Gamma_pos_of_pos x0).ne'
  field_simp <;> ring
#print axioms radial
#print axioms double_mellin
end
end AdS4CFT3.MellinProtectedDbarRealMellin
