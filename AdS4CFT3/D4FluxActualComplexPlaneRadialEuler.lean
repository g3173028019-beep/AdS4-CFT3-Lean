import AdS4CFT3.D4FluxActualHaarMonomialRecurrence
import AdS4CFT3.D4FluxActualNullCoframeTransform

/-! # Genuine complex-plane radial polynomials and Euler weights

In the actual real Cartesian coordinates of the round S⁷
write u_a=x_{2a}²+x_{2a+1}². The true polynomial ∏u_a^{e_a}
has degree twice the occupation and its Euler derivation in
any one physical two-plane is exactly 2e_a. These are
actual derivative identities, not assumptions about a
Dirichlet probability model for the complex coordinates.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualComplexPlaneRadialEuler
open MvPolynomial
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis plane plane_even plane_odd positive_even positive_odd)
open D4FluxChiralRaritaTwoFormRank (Axis)
abbrev Ex:=Fin 4→₀ℕ
def radius (a:Fin 4):P:=X (evenAxis a)^2+X (oddAxis a)^2
def radialMon (e:Ex):P:=∏a:Fin 4,radius a^(e a)
def euler (a:Fin 4) (f:P):P:=X (evenAxis a)*pderiv (evenAxis a) f+X (oddAxis a)*pderiv (oddAxis a) f
theorem even_injective:Function.Injective evenAxis:=by
  intro a b H
  simpa only [plane_even] using congrArg plane H
theorem odd_injective:Function.Injective oddAxis:=by
  intro a b H
  simpa only [plane_odd] using congrArg plane H
theorem even_odd_ne (a b:Fin 4):evenAxis a≠oddAxis b:=by
  intro H
  have E:=congrArg D4FluxActualNullCoframeTransform.positive H
  rw [positive_even,positive_odd] at E
  contradiction
theorem euler_one (a:Fin 4):euler a 1=0:=by simp [euler]
theorem euler_mul (a:Fin 4) (f g:P):euler a (f*g)=euler a f*g+f*euler a g:=by
  simp only [euler,pderiv_mul]
  ring
theorem euler_radius (a b:Fin 4):
    euler a (radius b)=if a=b then C 2*radius b else 0:=by
  by_cases H:a=b
  · subst b
    simp [euler,radius,pderiv_pow,pderiv_X_of_ne,even_odd_ne,Ne.symm (even_odd_ne a a),map_ofNat]
    ring
  · have E:evenAxis a≠evenAxis b:=fun e=>H (even_injective e)
    have O:oddAxis a≠oddAxis b:=fun e=>H (odd_injective e)
    simp [euler,radius,pderiv_pow,pderiv_X_of_ne,H,E,O,even_odd_ne,Ne.symm (even_odd_ne b a)]
theorem euler_power (a b:Fin 4) (m:ℕ):
    euler a (radius b^m)=C (if a=b then 2*(m:ℂ) else 0)*radius b^m:=by
  induction m with
  | zero=>simp [euler_one]
  | succ m IH=>
    rw [pow_succ,euler_mul,IH,euler_radius]
    by_cases H:a=b
    · simp [H,Nat.cast_succ,map_add,map_mul]
      ring
    · simp [H]
theorem euler_prod {ι:Type*} (a:Fin 4) (s:Finset ι) (f:ι→P) (w:ι→ℂ)
    (H:∀i∈s,euler a (f i)=C (w i)*f i):
    euler a (∏i∈s,f i)=C (∑i∈s,w i)*(∏i∈s,f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [euler_one]
  | insert i s hi IH=>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,euler_mul,H i (Finset.mem_insert_self _ _),
      IH (fun j hj=>H j (Finset.mem_insert_of_mem hj)),map_add]
    ring
theorem euler_radial (e:Ex) (a:Fin 4):
    euler a (radialMon e)=C (2*(e a:ℂ))*radialMon e:=by
  rw [radialMon,euler_prod a Finset.univ (fun b=>radius b^(e b))
    (fun b=>if a=b then 2*(e b:ℂ) else 0) (fun b _=>euler_power a b _)]
  rw [Finset.sum_ite_eq];simp
theorem radius_hom (a:Fin 4):(radius a).IsHomogeneous 2:=
  (isHomogeneous_X _ _).pow 2 |>.add ((isHomogeneous_X _ _).pow 2)
theorem radial_hom (e:Ex):(radialMon e).IsHomogeneous (2*e.degree):=by
  rw [Finsupp.degree_eq_sum,Finset.mul_sum,radialMon]
  apply IsHomogeneous.prod
  intro a _
  exact (radius_hom a).pow _
theorem radial_step (e:Ex) (a:Fin 4):
    radialMon (e+Finsupp.single a 1)=radius a*radialMon e:=by
  classical
  unfold radialMon
  simp only [Finsupp.add_apply,pow_add,Finset.prod_mul_distrib]
  have E:(∏b:Fin 4,radius b^(Finsupp.single a 1 b))=radius a:=by
    rw [Finset.prod_eq_single a]
    · simp
    · intro b _ H;simp [Finsupp.single_apply,Ne.symm H]
    · simp
  rw [E,mul_comm]
theorem radial_zero:radialMon 0=1:=by simp [radialMon]
end AdS4CFT3.D4FluxActualComplexPlaneRadialEuler
#print axioms AdS4CFT3.D4FluxActualComplexPlaneRadialEuler.euler_radial
#print axioms AdS4CFT3.D4FluxActualComplexPlaneRadialEuler.radial_hom
