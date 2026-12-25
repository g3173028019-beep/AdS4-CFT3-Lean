import AdS4CFT3.M2HiggsMixedTraceCenter
/-! # Symplectic splitting of the brane-center plane and the relative variables
Subtracting the two barycenters is a polynomial change of variables
with derivative delta_ij−1/N. Its exact chain rule and the
idempotence of this color projection prove that the full bracket of
centered observables is the centered evaluation of the projected
bracket. Independent of diagonal regularity. -/
noncomputable section
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}
def uniform (s:Bool)(P:Functions N):Functions N:=∑j:Fin N,pderiv (j,s) P
def rho (N:ℕ):Functions N:=C (N:ℂ)⁻¹

theorem uniform_X (s:Bool)(a:Coordinate N):
    uniform s (X a)=(if s=a.2 then 1 else 0):=by
  obtain ⟨j,b⟩:=a;by_cases e:s=b
  · subst b;simp [uniform,pderiv_X,Pi.single_apply]
  · have eb:b≠s:=Ne.symm e;simp [uniform,pderiv_X,Pi.single_apply,e,eb]
theorem uniform_mul (s:Bool)(P Q:Functions N):
    uniform s (P*Q)=P*uniform s Q+Q*uniform s P:=by
  simp only [uniform,pderiv_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;ring

theorem center_partial (s r:Bool)(i:Fin N):
    pderiv (i,s) (barycenter N r)=(if s=r then rho N else 0):=by
  by_cases e:s=r
  · subst r;simp [barycenter,pderiv_C_mul,map_sum,pderiv_X,Pi.single_apply,rho]
  · have er:r≠s:=Ne.symm e;simp [barycenter,pderiv_C_mul,map_sum,pderiv_X,Pi.single_apply,e,er]

theorem velocity_add (ρ:Functions N)(P Q:Functions N)(s:Bool)(i:Fin N):
    velocity ρ (P+Q) s i=velocity ρ P s i+velocity ρ Q s i:=by
  simp only [velocity,map_add,Finset.sum_add_distrib];ring
theorem velocity_mul (ρ:Functions N)(P Q:Functions N)(s:Bool)(i:Fin N):
    velocity ρ (P*Q) s i=P*velocity ρ Q s i+Q*velocity ρ P s i:=by
  change pderiv (i,s) (P*Q)-ρ*uniform s (P*Q)=
     P*(pderiv (i,s) Q-ρ*uniform s Q)+Q*(pderiv (i,s) P-ρ*uniform s P)
  rw [pderiv_mul,uniform_mul];ring

theorem chain_generator (s:Bool)(i:Fin N)(a:Coordinate N):
    pderiv (i,s) (projectCenter N (X a))=projectCenter N (velocity (rho N) (X a) s i):=by
  change pderiv (i,s) (projectCenter N (X a))=projectCenter N (pderiv (i,s) (X a)-rho N*uniform s (X a))
  rw [projector_generator,relativeVariable,map_sub,center_partial,uniform_X,map_sub,map_mul]
  have cons:projectCenter N (rho N)=rho N:=(projectCenter N).commutes _
  rw [pderiv_X,Pi.single_apply]
  split_ifs <;>simp [cons]

theorem physical_projection_chain (s:Bool)(i:Fin N)(P:Functions N):
    pderiv (i,s) (projectCenter N P)=projectCenter N (velocity (rho N) P s i):=by
  induction P using MvPolynomial.induction_on with
  | C c=>rw [show projectCenter N (C c)=C c from (projectCenter N).commutes _];simp [velocity]
  | add P Q p q=>rw [map_add,map_add,p,q,velocity_add,map_add]
  | mul_X P a p=>
    rw [map_mul,pderiv_mul,p,chain_generator,velocity_mul,map_add,map_mul,map_mul];ring

theorem traceless_slope [NeZero N] (x:Fin N→Functions N):
    (∑i:Fin N,(x i-rho N*∑j:Fin N,x j))=0:=by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←mul_assoc,show (N:Functions N)*rho N=1 from bary_scale,one_mul,sub_self]

theorem normalized_dot [NeZero N] (x y:Fin N→Functions N):
    (∑i:Fin N,(x i-rho N*∑j:Fin N,x j)*(y i-rho N*∑j:Fin N,y j))=
    (∑i:Fin N,x i*y i)-rho N*(∑i:Fin N,x i)*(∑i:Fin N,y i):=by
  rw [projected_pair,traceless_slope,mul_zero,sub_zero]
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul];ring

theorem restricted_half_bracket [NeZero N] (P Q:Functions N):
    halfBracket 0 (projectCenter N P) (projectCenter N Q)=projectCenter N (halfBracket (rho N) P Q):=by
  rw [halfBracket,zero_mul,zero_mul,sub_zero]
  simp only [physical_projection_chain,←map_mul,←map_sum]
  apply congrArg (projectCenter N)
  exact normalized_dot (fun i=>pderiv (i,false) P) (fun i=>pderiv (i,true) Q)

theorem relative_poisson_projection [NeZero N] (h:ℂ)(P Q:Functions N):
    braneBracket (C h) 0 (projectCenter N P) (projectCenter N Q)=
    projectCenter N (braneBracket (C h) (rho N) P Q):=by
  rw [braneBracket,braneBracket,map_mul,map_sub,restricted_half_bracket,restricted_half_bracket,
    show projectCenter N (C h)=C h from (projectCenter N).commutes _]

theorem no_translation_gradient [NeZero N](s:Bool)(P:Functions N):
    uniform s (projectCenter N P)=0:=by
  unfold uniform;simp only [physical_projection_chain,←map_sum,velocity,traceless_slope,map_zero]

theorem barycenter_x_generator (h P:Functions N):braneBracket h 0 (barycenter N false) P=h*rho N*uniform true P:=by
  rw [canonical_velocity]
  simp only [velocity,zero_mul,sub_zero,center_partial,if_true,Bool.true_eq_false,Bool.false_eq_true,if_false,differentiate,
    Finset.sum_const_zero,←Finset.mul_sum,uniform];ring
theorem barycenter_y_generator (h P:Functions N):braneBracket h 0 (barycenter N true) P= -(h*rho N*uniform false P):=by
  rw [canonical_velocity]
  simp only [velocity,zero_mul,sub_zero,center_partial,if_true,Bool.true_eq_false,Bool.false_eq_true,if_false,differentiate,
    Finset.sum_const_zero,←Finset.mul_sum,uniform];ring

theorem free_center_commutes_with_relative [NeZero N](h:Functions N)(s:Bool)(P:relativeRing N):
    braneBracket h 0 (barycenter N s) P.val=0:=by
  have fixed:projectCenter N P.val=P.val:=P.property.2
  have no(t:Bool):uniform t P.val=0:=by rw [←fixed];exact no_translation_gradient _ _
  cases s <;> simp [barycenter_x_generator,barycenter_y_generator,no]

theorem physical_free_center_bracket (h:Functions N)[NeZero N]:
    braneBracket h 0 (barycenter N false) (barycenter N true)=h*rho N:=by
  rw [barycenter_x_generator];unfold uniform;simp only [center_partial,if_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,show (N:Functions N)*rho N=1 from bary_scale,mul_one]

#print axioms relative_poisson_projection
#print axioms free_center_commutes_with_relative
#print axioms physical_free_center_bracket
end AdS4CFT3.M2HiggsMixedTrace

