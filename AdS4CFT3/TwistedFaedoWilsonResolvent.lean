import AdS4CFT3.TwistedFaedoWilsonGluing
import Mathlib.Analysis.SpecificLimits.Normed
/-! # Complete finite-rank Wilson winding tower in the sphere fixture
A resolvent sums the physical traces Tr U^m with the two independently
derived signed residues. Near zero it is genuinely their convergent
generating series. Its common denominator is quartic, not the quadratic
resolvent of one vacuum. -/
noncomputable section
namespace AdS4CFT3.Twisted.FaedoSphere.Wilson
open Complex Filter
def wind (m:ℕ)(x X:ℂ):ℂ:=x^m+X^m
def detPolynomial (p z:ℂ):ℂ:=1-p*z+z^2
def oneResolvent (p z:ℂ):ℂ:=(2-p*z)/detPolynomial p z

theorem characteristic_recurrence {x X:ℂ}(unit:x*X=1)(m:ℕ):
    wind (m+2) x X=(x+X)*wind (m+1) x X-wind m x X:=by
  unfold wind
  rw [pow_succ x (m+1),pow_succ X (m+1),pow_succ,pow_succ]
  linear_combination -(x^m+X^m)*unit

theorem one_resolvent_sum {x X z:ℂ}(unit:x*X=1)(lo:‖x*z‖<1)(hi:‖X*z‖<1):
    HasSum (fun m:ℕ=>wind m x X*z^m) (oneResolvent (x+X) z):=by
  have A:=hasSum_geometric_of_norm_lt_one lo
  have B:=hasSum_geometric_of_norm_lt_one hi
  have nn:(1-x*z)≠0:=sub_ne_zero.mpr (fun h=>by rw [←h,norm_one] at lo;exact lt_irrefl _ lo)
  have nn':(1-X*z)≠0:=sub_ne_zero.mpr (fun h=>by rw [←h,norm_one] at hi;exact lt_irrefl _ hi)
  have E:detPolynomial (x+X) z=(1-x*z)*(1-X*z):=by unfold detPolynomial;linear_combination -z^2*unit
  have v:(1-x*z)⁻¹+(1-X*z)⁻¹=oneResolvent (x+X) z:=by
    unfold oneResolvent;rw [E];apply (eq_div_iff (mul_ne_zero nn nn')).mpr
    calc _=((1-x*z)⁻¹*(1-x*z))*(1-X*z)+((1-X*z)⁻¹*(1-X*z))*(1-x*z):=by ring
         _=_:=by rw [inv_mul_cancel₀ nn,inv_mul_cancel₀ nn'];ring
  rw [←v];simpa only [wind,mul_pow,add_mul] using A.add B

/-- p is the midpoint of the two traces, not an eigenvalue of a
microscopic gauge matrix. For the lower and upper nodes p=−2∓i. -/
def sphereResolvent (p z:ℂ):ℂ:= -(z*(1-z^2))/(4*((detPolynomial p z)^2-3*z^2))
theorem two_resolvents_combine {p z:ℂ}(a:detPolynomial (p+radius) z≠0)(b:detPolynomial (p-radius) z≠0):
    (-radius/24)*oneResolvent (p+radius) z+
    (radius/24)*oneResolvent (p-radius) z=sphereResolvent p z:=by
  let A:=detPolynomial p z
  have u:detPolynomial (p+radius) z=A-radius*z:=by dsimp [A,detPolynomial];ring
  have v:detPolynomial (p-radius) z=A+radius*z:=by dsimp [A,detPolynomial];ring
  have de:A^2-3*z^2=detPolynomial (p+radius) z*detPolynomial (p-radius) z:=by
    rw [u,v];linear_combination z^2*radius_sq
  unfold oneResolvent sphereResolvent
  change _= -(z*(1-z^2))/(4*(A^2-3*z^2));rw [de];field_simp [a,b]
  rw [u,v];unfold A detPolynomial
  ring_nf;rw [radius_sq];ring

/-- Both real vacua are labeled by their *shifted Wilson values*;
their individual holonomies need not be real. -/
theorem full_lower_winding_series {x X t T y Y s S z:ℂ}
    (plus:Raw x X t T)(minus:Raw y Y s S)
    (p:generator x X=radius)(q:generator y Y= -radius)
    (n:ℤ)(hx:‖x*z‖<1)(hX:‖X*z‖<1)(hy:‖y*z‖<1)(hY:‖Y*z‖<1):
    HasSum (fun m:ℕ=>(originalSphereTerm n x X t T*wind m x X+
      originalSphereTerm n y Y s S*wind m y Y)*z^m) (sphereResolvent (-2-I) z):=by
  let c:ℂ:= -2-I
  have xp:x+X=c+radius:=by dsimp [c];unfold generator at p;linear_combination p
  have yp:y+Y=c-radius:=by dsimp [c];unfold generator at q;linear_combination q
  have ux:= (original_wilson_relation plus).2.2.1
  have uy:= (original_wilson_relation minus).2.2.1
  have den (a A:ℂ)(ua:a*A=1)(la:‖a*z‖<1)(lA:‖A*z‖<1):detPolynomial (a+A) z≠0:=by
    have e:detPolynomial (a+A) z=(1-a*z)*(1-A*z):=by unfold detPolynomial;linear_combination -z^2*ua
    rw [e];apply mul_ne_zero <;>apply sub_ne_zero.mpr
    · intro h;rw [←h,norm_one] at la;exact lt_irrefl _ la
    · intro h;rw [←h,norm_one] at lA;exact lt_irrefl _ lA
  have d1:=den x X ux hx hX;have d2:=den y Y uy hy hY
  rw [xp] at d1;rw [yp] at d2
  have L:originalSphereTerm n x X t T=(-radius/24):=by rw [original_sphere_functional plus,p]
  have R:originalSphereTerm n y Y s S=radius/24:=by rw [original_sphere_functional minus,q,neg_neg]
  have j:=((one_resolvent_sum ux hx hX).mul_left (-radius/24)).add
    ((one_resolvent_sum uy hy hY).mul_left (radius/24))
  rw [xp,yp,two_resolvents_combine d1 d2] at j
  simpa only [L,R,add_mul,mul_assoc] using j

#print axioms full_lower_winding_series
end AdS4CFT3.Twisted.FaedoSphere.Wilson
