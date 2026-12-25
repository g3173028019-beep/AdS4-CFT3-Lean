import AdS4CFT3.D4FluxRaritaHopfBasisTransform
import AdS4CFT3.D4FluxRaritaActualPolynomialOps

/-! # Independent complex Hopf polynomial coordinates at all levels

Use u_i=e_(2r)±i e_(2r+1) and z_i=u_i·x.  The actual invertible
linear matrix U gives the polynomial substitution from independent
Hopf coordinates to real Cartesian polynomial generators. Its
left inverse is the checked matrix V=U†/2, not an identification
z=bar z in the complex polynomial ring. The chain rule is derived
on the actual MvPolynomial substitution. This prepares the all-level
charge-resolved transverse polynomial operator rather than only
the degree-one coefficient projector. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfPolynomialCoordinates
open D4FluxRaritaActualPolynomialOps (P F)
open D4FluxRaritaHopfBasisTransform
open D4FluxChiralRaritaTwoFormRank (Axis)
open MvPolynomial

def z (i:Axis):P:=∑a:Axis,C (U a i)*X a
def cart (a:Axis):P:=∑i:Axis,C (V i a)*X i
def substitute:P→ₐ[ℂ] P:=aeval z
def unsubst:P→ₐ[ℂ] P:=aeval cart
theorem substitute_X (i:Axis):substitute (X i)=z i:=by simp [substitute]
theorem unsubst_X (a:Axis):unsubst (X a)=cart a:=by simp [unsubst]
theorem substitute_C (r:ℂ):substitute (C r)=C r:=by simp [substitute]
theorem unsubst_C (r:ℂ):unsubst (C r)=C r:=by simp [unsubst]

theorem coordinate_inverse (i:Axis):unsubst (z i)=X i:=by
  unfold z
  simp only [map_sum,map_mul,unsubst_X,unsubst_C,cart,Finset.mul_sum]
  simp only [←mul_assoc,←map_mul]
  rw [Finset.sum_comm]
  have H (j:Axis):(∑a:Axis,C (U a i * V j a)*X j)=(if j=i then X i else 0):=by
    rw [←Finset.sum_mul,←map_sum]
    simp_rw [mul_comm (U _ i)]
    rw [inverse]
    by_cases h:j=i <;>simp [h]
  simp only [H]
  simp
theorem inverse_poly (f:P):unsubst (substitute f)=f:=by
  induction f using MvPolynomial.induction_on with
  | C r=>rw [substitute_C,unsubst_C]
  | add p q hp hq=>simp [map_add,hp,hq]
  | mul_X p i hp=>rw [map_mul,map_mul,hp,substitute_X,coordinate_inverse]
theorem injective:Function.Injective substitute:=by
  intro f g H
  have E:=congrArg unsubst H
  simpa only [inverse_poly] using E

theorem coordinate_deriv (a i:Axis):pderiv a (z i)=C (U a i):=by
  classical
  simp only [z,map_sum,pderiv_C_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ h;simp [pderiv_X_of_ne h]
  · simp
theorem chain (a:Axis) (f:P):
    pderiv a (substitute f)=∑i:Axis,C (U a i)*substitute (pderiv i f):=by
  classical
  induction f using MvPolynomial.induction_on with
  | C r=>simp [substitute_C,pderiv_C]
  | add p q hp hq=>simp [map_add,hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p j hp=>
    rw [map_mul,pderiv_mul,hp,substitute_X,coordinate_deriv]
    simp only [pderiv_mul,map_add,map_mul,substitute_X,mul_add,Finset.sum_add_distrib]
    have A:(∑i:Axis,C (U a i)*(substitute (pderiv i p)*z j))=
        (∑i:Axis,C (U a i)*substitute (pderiv i p))*z j:=by
      rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
    rw [A]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [pderiv_X_self]
      ring
    · intro i _ h;simp [pderiv_X_of_ne (Ne.symm h)]
    · simp
theorem substitute_smul (r:ℂ) (f:P):substitute (r • f)=r • substitute f:=map_smul _ _ _
end AdS4CFT3.D4FluxRaritaHopfPolynomialCoordinates
#print axioms AdS4CFT3.D4FluxRaritaHopfPolynomialCoordinates.chain
#print axioms AdS4CFT3.D4FluxRaritaHopfPolynomialCoordinates.injective
