import AdS4CFT3.ThermalHairPolarCurrentJacobian

/-!
# Radial Bianchi closure from differentiating the angular momentum itself

The Hamiltonian fixes r²S c′ as a rational linear form, without division by z.
Differentiating this form and substituting the five evolution equations gives
the missing angular Einstein row as precisely −z E/(S Z²). Thus propagating
the t–r residual also recovers the second angular equation: it has not been
lost by the first-order reduction.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton

/-- Numerator of the transverse angular momentum Z r²S c′. -/
def angularCovector (r d s p V γ lam z : ℂ) : Vec :=
  ![(((s*s)*(1-((((γ*r)*r)*p)*p)))-(((s*lam)*d)/2)),
    ((((-1)*r)*s)*z),
    (((((2*r)*r)*z)*z)+((s*d)*(lam+2))),
    ((((((4*γ)*r)*s)*s)*p)-((((((2*γ)*r)*r)*s)*d)*V)),
    (((2*γ)*s)*p)]

/-- The derivative in an arbitrary radial background direction. -/
def angularDirection (r d s p V dr dd ds dp dV γ lam z : ℂ) : Vec :=
  ![(((((ds*s)+(s*ds))*(1-((((γ*r)*r)*p)*p)))+((s*s)*(0-(((((((γ*dr)*r)+((γ*r)*dr))*p)+(((γ*r)*r)*dp))*p)+((((γ*r)*r)*p)*dp)))))-((((ds*lam)*d)+((s*lam)*dd))/2)),
    (((((-1)*dr)*s)+(((-1)*r)*ds))*z),
    ((((((2*dr)*r)+((2*r)*dr))*z)*z)+(((ds*d)+(s*dd))*(lam+2))),
    (((((((((4*γ)*dr)*s)+(((4*γ)*r)*ds))*s)+((((4*γ)*r)*s)*ds))*p)+(((((4*γ)*r)*s)*s)*dp))-((((((((((2*γ)*dr)*r)+(((2*γ)*r)*dr))*s)+((((2*γ)*r)*r)*ds))*d)+(((((2*γ)*r)*r)*s)*dd))*V)+((((((2*γ)*r)*r)*s)*d)*dV))),
    ((((2*γ)*ds)*p)+(((2*γ)*s)*dp))]

theorem transverse_momentum {r s Z : ℂ} (rn : r≠0) (sn : s≠0) (en : Z≠0)
    (d p V γ lam z : ℂ) (w : Vec) :
    r^2*s*transverseSlope r d s Z p V γ lam z w=
      contracted (angularCovector r d s p V γ lam z) w/Z := by
  dsimp [transverseSlope,contracted,angularCovector];field_simp [rn,sn,en];ring

theorem angular_covector_jet {R D S P V : ℝ→ℂ} {x : ℝ} {dr dd ds dp dV : ℂ}
    (jr : HasDerivAt R dr x) (jd : HasDerivAt D dd x) (js : HasDerivAt S ds x)
    (jp : HasDerivAt P dp x) (jv : HasDerivAt V dV x) (γ lam z : ℂ) :
    HasDerivAt (fun t=>angularCovector (R t) (D t) (S t) (P t) (V t) γ lam z)
      (angularDirection (R x) (D x) (S x) (P x) (V x) dr dd ds dp dV γ lam z) x := by
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · apply (((js.fun_mul js).fun_mul ((hasDerivAt_const x (1:ℂ)).fun_sub (((((hasDerivAt_const x (γ:ℂ)).fun_mul jr).fun_mul jr).fun_mul jp).fun_mul jp))).fun_sub (((js.fun_mul (hasDerivAt_const x (lam:ℂ))).fun_mul jd).div_const (2:ℂ))).congr_deriv
    dsimp [angularDirection];ring
  · apply ((((hasDerivAt_const x (-1:ℂ)).fun_mul jr).fun_mul js).fun_mul (hasDerivAt_const x (z:ℂ))).congr_deriv
    dsimp [angularDirection];ring
  · apply ((((((hasDerivAt_const x (2:ℂ)).fun_mul jr).fun_mul jr).fun_mul (hasDerivAt_const x (z:ℂ))).fun_mul (hasDerivAt_const x (z:ℂ))).fun_add ((js.fun_mul jd).fun_mul ((hasDerivAt_const x (lam:ℂ)).fun_add (hasDerivAt_const x (2:ℂ))))).congr_deriv
    dsimp [angularDirection];ring
  · apply (((((((hasDerivAt_const x (4:ℂ)).fun_mul (hasDerivAt_const x (γ:ℂ))).fun_mul jr).fun_mul js).fun_mul js).fun_mul jp).fun_sub (((((((hasDerivAt_const x (2:ℂ)).fun_mul (hasDerivAt_const x (γ:ℂ))).fun_mul jr).fun_mul jr).fun_mul js).fun_mul jd).fun_mul jv)).congr_deriv
    dsimp [angularDirection];ring
  · apply ((((hasDerivAt_const x (2:ℂ)).fun_mul (hasDerivAt_const x (γ:ℂ))).fun_mul js).fun_mul jp).congr_deriv
    dsimp [angularDirection];ring

def angularDrive (r d s p V γ lam z : ℂ) (w : Vec) :=
  (z^2*r^2/s+d*(lam+2))*w 2+s*(1-γ*r^2*p^2)*w 0-(2*γ*d*r^2*V-4*γ*r*s*p)*w 3

set_option maxHeartbeats 1000000 in
theorem radial_bianchi_elimination {r s Z : ℂ} (rn : r≠0) (sn : s≠0) (en : Z≠0)
    (d p V U γ lam z : ℂ) (w : Vec) :
    let a:=angularCovector r d s p V γ lam z
    let a':=angularDirection r d s p V 1 (dLapse r d p γ) (dSpeed r s Z p γ)
      (dProfile r d s Z p V γ) (U*p) γ lam z
    let w':=vectorField r d s Z p V U γ lam z w
    ((contracted a' w+contracted a w')*Z-contracted a w*dRedshift r d s p γ)/Z^2-
      angularDrive r d s p V γ lam z w = -z*contracted (covector r d s Z p V γ lam z) w/(s*Z^2) := by
  dsimp [contracted,covector,angularCovector,angularDirection,vectorField,transverseSlope,angularDrive,
    dLapse,dSpeed,dRedshift,dProfile,row0,row1,row2,row3,row4]
  field_simp [rn,sn,en];ring

#print axioms radial_bianchi_elimination
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton
