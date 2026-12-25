import AdS4CFT3.M2HiggsMixedTracePoisson
/-! # Hamiltonian action and exact center removal on the invariant chiral ring
The partial derivative formula is a derivation in either entry. Its
Weyl covariance proves closure of *all* invariant polynomials, not only
of a set of traces. For the relative projector the two translational
center traces Poisson-commute with every labeled polynomial. -/
noncomputable section
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}
def velocity (ρ:Functions N)(P:Functions N)(s:Bool)(i:Fin N):Functions N:=
  pderiv (i,s) P-ρ*∑j:Fin N,pderiv (j,s) P
def differentiate (v:Fin N→Functions N)(s:Bool)(Q:Functions N):Functions N:=
  ∑i:Fin N,v i*pderiv (i,s) Q

theorem projected_pair (ρ:Functions N)(f g:Fin N→Functions N):
    (∑i:Fin N,(f i-ρ*∑j:Fin N,f j)*g i)=(∑i:Fin N,f i*g i)-ρ*(∑j:Fin N,f j)*(∑j:Fin N,g j):=by
  simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem canonical_velocity (h ρ P Q:Functions N):
    braneBracket h ρ P Q=h*(differentiate (velocity ρ P false) true Q-
      differentiate (velocity ρ P true) false Q):=by
  simp only [braneBracket,halfBracket,differentiate,velocity,projected_pair]
  have swap:(∑i:Fin N,pderiv (i,false) Q*pderiv (i,true) P)=
       ∑i:Fin N,pderiv (i,true) P*pderiv (i,false) Q:=by apply Finset.sum_congr rfl;intro i _;ring
  rw [swap];ring
theorem gradient_add (v:Fin N→Functions N)(s:Bool)(P Q:Functions N):
    differentiate v s (P+Q)=differentiate v s P+differentiate v s Q:=by
  simp [differentiate,mul_add,Finset.sum_add_distrib]
theorem gradient_mul (v:Fin N→Functions N)(s:Bool)(P Q:Functions N):
    differentiate v s (P*Q)=P*differentiate v s Q+Q*differentiate v s P:=by
  simp only [differentiate,pderiv_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;ring

theorem flow_add (h ρ P Q Z:Functions N):
    braneBracket h ρ P (Q+Z)=braneBracket h ρ P Q+braneBracket h ρ P Z:=by
  simp only [canonical_velocity,gradient_add];ring
theorem flow_mul (h ρ P Q Z:Functions N):
    braneBracket h ρ P (Q*Z)=Q*braneBracket h ρ P Z+Z*braneBracket h ρ P Q:=by
  simp only [canonical_velocity,gradient_mul];ring
theorem flow_constant (h ρ P:Functions N)(r:ℂ):braneBracket h ρ P (C r)=0:=by
  simp [canonical_velocity,differentiate]
theorem alternating_flow (h ρ P Q:Functions N):braneBracket h ρ P Q= -braneBracket h ρ Q P:=by
  simp only [braneBracket];ring

theorem relabel_injective (g:Equiv.Perm (Fin N)):Function.Injective (relabel g):=by
  intro a b e
  have hi:=congrArg (fun c:Coordinate N=>c.1) e
  have hs:=congrArg (fun c:Coordinate N=>c.2) e
  exact Prod.ext (g.injective hi) hs
theorem relabel_derivative (g:Equiv.Perm (Fin N))(P:Functions N)(s:Bool)(i:Fin N):
    pderiv (g i,s) (action g P)=action g (pderiv (i,s) P):=
  MvPolynomial.pderiv_rename (relabel_injective g) (i,s) P

theorem relabel_half (g:Equiv.Perm (Fin N))(ρ P Q:Functions N):
    action g (halfBracket ρ P Q)=halfBracket (action g ρ) (action g P) (action g Q):=by
  simp only [halfBracket,map_sub,map_mul,map_sum,←relabel_derivative]
  have prod := Equiv.sum_comp g (fun i=>pderiv (i,false) (action g P)*pderiv (i,true) (action g Q))
  have l:=Equiv.sum_comp g (fun i=>pderiv (i,false) (action g P))
  have r:=Equiv.sum_comp g (fun i=>pderiv (i,true) (action g Q))
  rw [prod,l,r]

theorem closed_on_physical_ring (h ρ:ℂ){P Q:Functions N}(p:P∈invariantRing N)(q:Q∈invariantRing N):
    braneBracket (C h) (C ρ) P Q∈invariantRing N:=by
  intro g;rw [braneBracket,map_mul,map_sub,relabel_half,relabel_half,
    show action g (C ρ)=C ρ from (action g).commutes ρ,
    show action g (C h)=C h from (action g).commutes h,p g,q g]

def translation (N:ℕ)(side:Bool):Functions N:=mixedTrace N (if side then (0,1) else (1,0))

theorem translation_gradient (u v:Bool)(i:Fin N):
    pderiv (i,v) (translation N u)=(if u=v then 1 else 0):=by
  rw [translation,diagonal_gradient];cases u <;>cases v <;>simp [multiplicity,peel,particle]

theorem translation_has_no_relative_velocity [NeZero N] (u s:Bool)(i:Fin N):
    velocity (C (N:ℂ)⁻¹) (translation N u) s i=0:=by
  have ne:(N:ℂ)≠0:=by exact_mod_cast NeZero.ne N
  simp only [velocity,translation_gradient,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  by_cases e:u=s
  · rw [if_pos e];simp only [nsmul_one,←map_natCast C N,←map_mul,inv_mul_cancel₀ ne,map_one,sub_self]
  · simp [e]

theorem center_is_casimir [NeZero N] (h:Functions N)(s:Bool)(P:Functions N):
    braneBracket h (C (N:ℂ)⁻¹) (translation N s) P=0:=by
  simp [canonical_velocity,differentiate,translation_has_no_relative_velocity]

#print axioms closed_on_physical_ring
#print axioms center_is_casimir
end AdS4CFT3.M2HiggsMixedTrace

