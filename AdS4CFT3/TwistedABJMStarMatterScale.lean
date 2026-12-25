import AdS4CFT3.TwistedABJMCyclicOnShellHandle
import AdS4CFT3.TwistedABJMStarJacobianScale
/-! # Two chiral quartet zeros cancel the pole degree of a V handle
An exceptional relative holonomy a(1+t/u) meets two zeros of the
four-chiral polynomial, not just the zero of its BAE ratio. The
entire quartet measure is t^2 times an analytic factor. The two
exceptional edges in the rank-two star give exactly t⁴, matching
the squared t⁻^2 Jacobian. The Cartan and Weyl factors of the
original genus-three handle are retained throughout. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter Matrix

def relativeChiral (a b t r:ℂ):ℂ:=
  (r-a)*(r-b)*(1-a⁻¹*Complex.exp t*r)*(1-b⁻¹*Complex.exp (-t)*r)/r^2

def firstChiralScale (a b t u:ℂ):ℂ:=
  let r:=resolvedA a t u;
  (-(a/u^2))*(r-b)*(Complex.exp t+u*expSlope t)*(1-b⁻¹*Complex.exp (-t)*r)/r^2
def secondChiralScale (a b t v:ℂ):ℂ:=
  let r:=resolvedB b t v;
  (-(b/v^2))*(r-a)*(Complex.exp (-t)-v*expSlope (-t))*(1-a⁻¹*Complex.exp t*r)/r^2

theorem first_chiral_zero_order_two {a b t u:ℂ}(na:a≠0)(nu:u≠0):
    relativeChiral a b t (resolvedA a t u)=t^2*firstChiralScale a b t u:=by
  let r:=resolvedA a t u
  let R:=Complex.exp t+u*expSlope t
  have e:r-a=a*t/u:=by unfold r resolvedA;ring
  have f:1-a⁻¹*Complex.exp t*r= -t/u*R:=by
    have E:=first_numerator_resolved a t u nu
    change a-Complex.exp t*r=(a-r)*R at E
    have e':a-r= -(a*t/u):=by linear_combination -e
    calc
      _=(a-Complex.exp t*r)/a:=by field_simp [na]
      _=_:=by rw [E,e'];field_simp [na,nu] <;>ring
  change (r-a)*(r-b)*(1-a⁻¹*Complex.exp t*r)*(1-b⁻¹*Complex.exp (-t)*r)/r^2=
    t^2*((-(a/u^2))*(r-b)*R*(1-b⁻¹*Complex.exp (-t)*r)/r^2)
  rw [e,f];ring

theorem second_chiral_zero_order_two {a b t v:ℂ}(nb:b≠0)(nv:v≠0):
    relativeChiral a b t (resolvedB b t v)=t^2*secondChiralScale a b t v:=by
  let r:=resolvedB b t v
  let R:=Complex.exp (-t)-v*expSlope (-t)
  have e:r-b=b*t/v:=by unfold r resolvedB;ring
  have f:1-b⁻¹*Complex.exp (-t)*r= -t/v*R:=by
    have E:=second_numerator_resolved b t v nv
    change b-Complex.exp (-t)*r=(b-r)*R at E
    have e':b-r= -(b*t/v):=by linear_combination -e
    calc
      _=(b-Complex.exp (-t)*r)/b:=by field_simp [nb]
      _=_:=by rw [E,e'];field_simp [nb,nv] <;>ring
  change (r-a)*(r-b)*(1-a⁻¹*Complex.exp t*r)*(1-b⁻¹*Complex.exp (-t)*r)/r^2=
    t^2*((-(b/v^2))*(r-a)*R*(1-a⁻¹*Complex.exp t*r)/r^2)
  rw [e,f];ring

theorem first_chiral_boundary_coefficient {a b u:ℂ}(na:a≠0)(nb:b≠0)(nu:u≠0):
    firstChiralScale a b 0 u=(a-b)^2*(1+u)/(a*b*u^2):=by
  simp only [firstChiralScale,resolvedA,zero_div,add_zero,neg_zero,Complex.exp_zero,mul_one,one_mul,expSlope_at_zero]
  field_simp [na,nb,nu] <;>ring

theorem second_chiral_boundary_coefficient {a b v:ℂ}(na:a≠0)(nb:b≠0)(nv:v≠0):
    secondChiralScale a b 0 v=(a-b)^2*(1-v)/(a*b*v^2):=by
  simp only [secondChiralScale,resolvedB,zero_div,add_zero,neg_zero,Complex.exp_zero,mul_one,one_mul,expSlope_at_zero]
  field_simp [na,nb,nv] <;>ring

theorem rank_two_cartan_is_removed (a b t:ℂ)(x y:Fin 2→ℂ)(nx:∀i,x i≠0)(ny:∀j,y j≠0):
    chiralNumerator (pairedMass a b t) x y=
      cartanWeight x y^2*(∏i:Fin 2,∏j:Fin 2,relativeChiral a b t (y j/x i)):=by
  have eq(i j:Fin 2):fourChirals (pairedMass a b t) (x i) (y j)=
      (x i*y j)^2*relativeChiral a b t (y j/x i):=by
    change (y j-a*x i)*(y j-b*x i)*(x i-a⁻¹*Complex.exp t*y j)*(x i-b⁻¹*Complex.exp (-t)*y j)=_
    unfold relativeChiral;field_simp [nx i,ny j]
  simp only [chiralNumerator,eq,prod_mul_distrib]
  have C:(∏i:Fin 2,∏j:Fin 2,(x i*y j)^2)=cartanWeight x y^2:=by
    simp [Fin.prod_univ_two,cartanWeight];ring
  rw [C]

theorem rank_two_original_handle_factorization {k:ℕ}{τ a b t:ℂ}(x y:Fin 2→ℂ)
    (nx:∀i,x i≠0)(ny:∀j,y j≠0)(S:solutions k τ (pairedMass a b t) x y):
    handleElement k τ (pairedMass a b t) x y=
      (originalLogJacobian (k:ℂ) (pairedMass a b t) x y).det^2*
      (∏i:Fin 2,∏j:Fin 2,relativeChiral a b t (y j/x i))/(vectorWeyl x*vectorWeyl y)^2:=by
  have nz:cartanWeight x y≠0:=prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (mul_ne_zero (nx i) (ny i)))
  rw [handleElement,original_on_solutions S,rank_two_cartan_is_removed a b t x y nx ny,
      fullDenominator,Fintype.card_fin,mul_pow]
  norm_num
  by_cases e:vectorWeyl x*vectorWeyl y=0
  · simp [e]
  · field_simp [nz,e] <;>ring

theorem physical_pair_weyl_vector (x:Fin 2→ℂ):
    vectorWeyl x=(1-x 1/x 0)*(1-x 0/x 1):=by
  simp [vectorWeyl,vectorEntry,Fin.prod_univ_two]

#print axioms first_chiral_zero_order_two
#print axioms rank_two_original_handle_factorization
end AdS4CFT3.Twisted.CyclicSector.Star

