import AdS4CFT3.TwistedABJMMatter
import AdS4CFT3.TwistedFlavorTrueBarycenter
/-! # General-charge Ramond insertion and the exact Bethe scattering
The half-fugacity sign is derived from the original four real chemical
potentials summing to 2π; it is not set by analogy with equal masses. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Set Chamber Chamber.Homotopy Independent Baryonic Physical RadialBethe
open AdS4CFT3.TwistedCircleProduct AdS4CFT3.TwistedChiralFactor AdS4CFT3.TwistedABJMMatter
def liftΔ (F:Fin 4→ℝ):Fin 4→ℂ:=fun i=>(F i:ℂ)
theorem lift_fug (F:Fin 4→ℝ)(i:Fin 4):fugacity (liftΔ F i)=physicalY F i:=by unfold fugacity liftΔ physicalY Strip.phaseM Strip.imShift;rw [mul_comm]
theorem lift_sign {F:Fin 4→ℝ}(total:∑i,F i=2*Real.pi):((half (liftΔ F 0)*half (liftΔ F 1))*half (liftΔ F 2))*half (liftΔ F 3)= -1:=by
  have z:(F 0:ℂ)+(F 1:ℂ)+(F 2:ℂ)+(F 3:ℂ)=2*(Real.pi:ℂ):=by rw [Fin.sum_univ_four] at total;exact_mod_cast total
  unfold half liftΔ;rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  rw [show I*(F 0:ℂ)/2+I*(F 1:ℂ)/2+I*(F 2:ℂ)/2+I*(F 3:ℂ)/2=(Real.pi:ℂ)*I by linear_combination (I/2)*z]
  exact Complex.exp_pi_mul_I
theorem regular_of_chiral {u:ℂ}(h:1-fugacity u≠0):AdS4CFT3.TwistedCircleProduct.regular u:=by
  intro n z;apply h;rw [z,fugacity,show exp (I*(2*(Real.pi:ℂ)*n))=1 by apply Complex.exp_eq_one_iff.mpr;refine ⟨n,?_⟩;ring,sub_self]
theorem matter_regular {F:Fin 4→ℝ}{v:ℂ}(R:Abelian.reg (physicalY F) (fugacity v)⁻¹):Reg (liftΔ F) v:=by
  let Y:=physicalY F;let s:=fugacity v;have nz:s≠0:=fne v
  have p(i:Fin 4)(z:Y i-s⁻¹≠0):AdS4CFT3.TwistedCircleProduct.regular (v+liftΔ F i):=by
    apply regular_of_chiral;rw [f_add,lift_fug]
    change 1-s*Y i≠0
    rw [show 1-s*Y i= -s*(Y i-s⁻¹) by field_simp;ring];exact mul_ne_zero (neg_ne_zero.mpr nz) z
  have m(i:Fin 4)(z:1-Y i*s⁻¹≠0):AdS4CFT3.TwistedCircleProduct.regular (-v+liftΔ F i):=by
    apply regular_of_chiral;rw [f_add,lift_fug,f_neg,mul_comm];exact z
  exact ⟨p 0 (left_ne_zero_of_mul R.2),p 1 (right_ne_zero_of_mul R.2),m 2 (left_ne_zero_of_mul R.1),m 3 (right_ne_zero_of_mul R.1)⟩
private theorem split_algebra {t a b c d:ℂ}(nz:t≠0)(an:a≠0)(bn:b≠0)(cn:c≠0)(dn:d≠0)
    (aa:a^2-(t^2)⁻¹≠0)(bb:b^2-(t^2)⁻¹≠0)(cc:1-c^2*(t^2)⁻¹≠0)(dd:1-d^2*(t^2)⁻¹≠0):
    (t*a/(1-t^2*a^2)*(t*b/(1-t^2*b^2)))/(t⁻¹*c/(1-(t^2)⁻¹*c^2)*(t⁻¹*d/(1-(t^2)⁻¹*d^2)))*(a*b*c*d)=
      a^2*b^2*((1-c^2*(t^2)⁻¹)*(1-d^2*(t^2)⁻¹)/((a^2-(t^2)⁻¹)*(b^2-(t^2)⁻¹))):=by
  have id(x:ℂ):1-t^2*x^2= -(t^2)*(x^2-(t^2)⁻¹):=by field_simp;ring
  rw [id a,id b,mul_comm ((t^2)⁻¹) (c^2),mul_comm ((t^2)⁻¹) (d^2)]
  field_simp [nz,an,bn,cn,dn,aa,bb,cc,dd] <;>ring
set_option maxHeartbeats 900000 in
theorem ramond_scatter {F:Fin 4→ℝ}(total:∑i,F i=2*Real.pi){v:ℂ}(R:Abelian.reg (physicalY F) (fugacity v)⁻¹):
    insertion (liftΔ F) v= -Abelian.scattering (physicalY F) (fugacity v)⁻¹:=by
  let A:=liftΔ F;let t:=half v;let h:=fun i=>half (A i);let Y:=physicalY F
  have y(i:Fin 4):Y i=(h i)^2:=(lift_fug F i).symm.trans (half_squared _).symm
  have sq:fugacity v=t^2:=(half_squared _).symm
  have plus(i:Fin 4):weight (v+A i)=t*h i/(1-t^2*(h i)^2):=by rw [weight,half_add,f_add,←half_squared v,←half_squared (A i)]
  have minus(i:Fin 4):weight (-v+A i)=t⁻¹*h i/(1-(t^2)⁻¹*(h i)^2):=by rw [weight,half_add,f_add,half_neg,f_neg,←half_squared v,←half_squared (A i)]
  have rr:Abelian.reg Y ((t^2)⁻¹):=by simpa only [←sq] using R
  have aa: (h 0)^2-(t^2)⁻¹≠0:=by rw [←y];exact left_ne_zero_of_mul rr.2
  have bb: (h 1)^2-(t^2)⁻¹≠0:=by rw [←y];exact right_ne_zero_of_mul rr.2
  have cc: 1-(h 2)^2*(t^2)⁻¹≠0:=by rw [←y];exact left_ne_zero_of_mul rr.1
  have dd: 1-(h 3)^2*(t^2)⁻¹≠0:=by rw [←y];exact right_ne_zero_of_mul rr.1
  have nn(i:Fin 4):h i≠0:=half_ne _
  have hEq:=split_algebra (half_ne v) (nn 0) (nn 1) (nn 2) (nn 3) aa bb cc dd
  have lhs:insertion A v*(h 0*h 1*h 2*h 3)=Abelian.scattering Y (fugacity v)⁻¹:=by
    unfold insertion Abelian.scattering Abelian.numer Abelian.denom;rw [plus,plus,minus,minus,sq,y,y,y,y];exact hEq
  have sign:h 0*h 1*h 2*h 3= -1:=lift_sign total;rw [sign,mul_neg_one] at lhs;linear_combination -lhs
#print axioms ramond_scatter
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
