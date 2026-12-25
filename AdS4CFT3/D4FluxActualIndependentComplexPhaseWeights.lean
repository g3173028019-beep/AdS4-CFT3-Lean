import AdS4CFT3.D4FluxActualComplexPlaneRadialEuler

/-! # Four independent true complex-plane charges on S⁷ polynomials

The holomorphic and antiholomorphic null coordinates are
actual real Cartesian linear combinations. Under a genuine
orbital generator in any one of the four planes they carry
opposite unit charge in that plane and zero elsewhere.
By the actual derivative product rule, a monomial of
four-complex-coordinate occupations has the precise four
independent characters. This is stronger than the single
Hopf charge sum and will enforce the actual angular
off-diagonal overlap selection. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualIndependentComplexPhaseWeights
open MvPolynomial
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis)
open D4FluxActualComplexPlaneRadialEuler (Ex radius radialMon even_injective odd_injective even_odd_ne)
open D4FluxRealSphereRotationalGreen (generator)
def sign (b:Bool):ℂ:=if b then Complex.I else -Complex.I
def coordinate (b:Bool) (a:Fin 4):P:=X (evenAxis a)+C (sign b)*X (oddAxis a)
def mode (b:Bool) (e:Ex):P:=∏a:Fin 4,coordinate b a^(e a)
def orbital (a:Fin 4) (f:P):P:=generator (evenAxis a) (oddAxis a) f
theorem orbital_one (a:Fin 4):orbital a 1=0:=by simp [orbital,generator]
theorem orbital_mul (a:Fin 4) (f g:P):orbital a (f*g)=orbital a f*g+f*orbital a g:=by
  simp only [orbital,generator,pderiv_mul]
  ring
theorem sign_sq (b:Bool):sign b^2= -1:=by
  cases b <;> simp [sign,Complex.I_sq]
theorem orbital_coordinate (b:Bool) (a j:Fin 4):
    orbital a (coordinate b j)=C (if a=j then sign b else 0)*coordinate b j:=by
  by_cases H:a=j
  · subst j
    simp only [orbital,generator,coordinate,map_add,pderiv_mul,pderiv_C,zero_mul,zero_add,
      pderiv_X_self,pderiv_X_of_ne (even_odd_ne a a),pderiv_X_of_ne (Ne.symm (even_odd_ne a a)),
      mul_one,mul_zero,add_zero,if_pos rfl]
    have E:C (sign b)*C (sign b)=(-1:P):=by
      rw [←map_mul,←pow_two,sign_sq,map_neg,map_one]
    calc
      _=C (sign b)*X (evenAxis a)-X (oddAxis a):=by ring
      _=_:=by simp only [ite_true];rw [mul_add,←mul_assoc,E];ring
  · have E:evenAxis a≠evenAxis j:=fun e=>H (even_injective e)
    have O:oddAxis a≠oddAxis j:=fun e=>H (odd_injective e)
    simp [orbital,generator,coordinate,H,E,O,even_odd_ne,Ne.symm (even_odd_ne j a)]
theorem orbital_power (b:Bool) (a j:Fin 4) (n:ℕ):
    orbital a (coordinate b j^n)=C (if a=j then sign b*(n:ℂ) else 0)*coordinate b j^n:=by
  induction n with
  | zero=>simp [orbital_one]
  | succ n IH=>
    rw [pow_succ,orbital_mul,IH,orbital_coordinate]
    by_cases H:a=j
    · simp [H,Nat.cast_succ,mul_add,map_add,map_mul]
      ring
    · simp [H]
theorem orbital_prod {ι:Type*} (a:Fin 4) (s:Finset ι) (f:ι→P) (w:ι→ℂ)
    (H:∀i∈s,orbital a (f i)=C (w i)*f i):
    orbital a (∏i∈s,f i)=C (∑i∈s,w i)*(∏i∈s,f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [orbital_one]
  | insert i s hi IH=>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,orbital_mul,H i (Finset.mem_insert_self _ _),
      IH (fun j hj=>H j (Finset.mem_insert_of_mem hj)),map_add]
    ring
theorem exact_plane_weight (b:Bool) (e:Ex) (a:Fin 4):
    orbital a (mode b e)=C (sign b*(e a:ℂ))*mode b e:=by
  rw [mode,orbital_prod a Finset.univ (fun j=>coordinate b j^(e j))
    (fun j=>if a=j then sign b*(e j:ℂ) else 0) (fun j _=>orbital_power b a j _)]
  rw [Finset.sum_ite_eq];simp
theorem coordinate_radius (a:Fin 4):coordinate false a*coordinate true a=radius a:=by
  unfold coordinate radius
  simp only [show sign false= -Complex.I from rfl,show sign true=Complex.I from rfl,map_neg]
  have E:C Complex.I*C Complex.I=(-1:P):=by rw [←map_mul,Complex.I_mul_I,map_neg,map_one]
  calc
    _=X (evenAxis a)^2-(C Complex.I*C Complex.I)*X (oddAxis a)^2:=by ring
    _=_:=by rw [E];ring
theorem conjugate_product_radius (e:Ex):mode false e*mode true e=radialMon e:=by
  rw [mode,mode,←Finset.prod_mul_distrib,radialMon]
  apply Finset.prod_congr rfl
  intro a _
  rw [←mul_pow,coordinate_radius]
theorem mode_add (b:Bool) (e f:Ex):mode b (e+f)=mode b e*mode b f:=by
  simp only [mode,Finsupp.add_apply,pow_add,Finset.prod_mul_distrib]
theorem orbital_pair (e f:Ex) (a:Fin 4):
    orbital a (mode false e*mode true f)=C (Complex.I*((f a:ℂ)-(e a:ℂ)))*(mode false e*mode true f):=by
  rw [orbital_mul,exact_plane_weight,exact_plane_weight]
  simp only [show sign false= -Complex.I from rfl,show sign true=Complex.I from rfl,neg_mul,map_neg,map_sub,map_mul]
  ring
end AdS4CFT3.D4FluxActualIndependentComplexPhaseWeights
#print axioms AdS4CFT3.D4FluxActualIndependentComplexPhaseWeights.orbital_pair
#print axioms AdS4CFT3.D4FluxActualIndependentComplexPhaseWeights.conjugate_product_radius
