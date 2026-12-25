import AdS4CFT3.TwistedAlgebraicBAE
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # Logarithmic finite-rank Bethe Jacobian, differentiated from the rational map
The block entries are an output of differentiating every gauge eigenvalue
along xₐ→xₐ exp(s vₐ). Away from a true root the derivative of the ordinary
product has the additional prefactor BAE_product, made explicit here. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset MvPolynomial
open scoped BigOperators Matrix
def scatter (z:ℂ):ℂ:= -4*(I*z)/((1-I*z)*(1+I*z))
def hPrime (z:ℂ):ℂ:= -4*I*(1-I*z)/(1+I*z)^3
theorem deriv_hyper {z:ℂ}(h:1+I*z≠0):HasDerivAt FiniteBethe.hyper (hPrime z) z:=by
  have a:HasDerivAt (fun x:ℂ=>I*x) I z:=by simpa using (hasDerivAt_id z).const_mul I
  have e:=((a.const_sub 1).pow 2).div ((a.const_add 1).pow 2) (pow_ne_zero _ h)
  convert e using 1 <;>first | rfl | (unfold hPrime;norm_num;field_simp;ring)
theorem deriv_ratio {z:ℂ}(h₁:1-I*z≠0)(h₂:1+I*z≠0):
    hPrime z*z=FiniteBethe.hyper z*scatter z:=by
  unfold hPrime FiniteBethe.hyper scatter;field_simp
def G {N:ℕ}(z:Point N)(i j:Fin N):ℂ:=scatter (z (high j)/z (low i))
def tangent {N:ℕ}(k:ℂ)(g:Fin N→Fin N→ℂ)(v:Point N)(u:Cartan N):ℂ:=k*v u+(match u with
  | .inl i=>∑j,g i j*(v (high j)-v (low i))
  | .inr j=>∑i,g i j*(v (high j)-v (low i)))
def jMatrix {N:ℕ}(k:ℂ)(g:Fin N→Fin N→ℂ):Matrix (Cartan N) (Cartan N) ℂ:=fun u v=>match u,v with
  | .inl i,.inl j=>if i=j then k-∑l,g i l else 0
  | .inl i,.inr j=>g i j
  | .inr j,.inl i=> -g i j
  | .inr j,.inr l=>if j=l then k+∑i,g i j else 0
theorem jac_action {N:ℕ}(k:ℂ)(g:Fin N→Fin N→ℂ)(v:Point N)(u:Cartan N):
    (jMatrix k g).mulVec v u=tangent k g v u:=by
  cases u with
  | inl i=>
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,jMatrix,tangent,low,high,
      ite_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib,mul_sub,sub_mul];ring
  | inr j=>
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,jMatrix,tangent,low,high,
      ite_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib,mul_sub,add_mul];ring
private theorem flow_power (x v:ℂ)(k:ℕ):
    HasDerivAt (fun s:ℂ=>(FiniteBethe.wiggle x v s)^k) (x^k*(k*v)) 0:=by
  have d:HasDerivAt (fun t:ℂ=>t*v) v 0:=by simpa using (hasDerivAt_id (0:ℂ)).mul_const v
  have e:HasDerivAt (FiniteBethe.wiggle x v) (x*v) 0:=by change HasDerivAt (fun t:ℂ=>x*Complex.exp (t*v)) (x*v) 0;simpa using d.cexp.const_mul x
  cases k with
  | zero=>simpa using (hasDerivAt_const (0:ℂ) (1:ℂ))
  | succ k=>apply (e.pow (k+1)).congr_deriv;simp only [FiniteBethe.wiggle,mul_zero,zero_mul,Complex.exp_zero,mul_one,Nat.add_sub_cancel,pow_succ];ring
private theorem flow_pair {x y:ℂ}(hx:x≠0)(v w:ℂ)(h₁:1-I*(y/x)≠0)(h₂:1+I*(y/x)≠0):
    HasDerivAt (fun s:ℂ=>FiniteBethe.hyper (FiniteBethe.wiggle y w s/FiniteBethe.wiggle x v s))
      (FiniteBethe.hyper (y/x)*(scatter (y/x)*(w-v))) 0:=by
  have e:=(FiniteBethe.log_directions hx (deriv_hyper h₂) 0 v w).1
  simpa only [FiniteBethe.F,pow_zero,one_mul,Nat.cast_zero,zero_mul,zero_add,deriv_ratio h₁ h₂,mul_assoc] using e
private theorem flow_prod {ι:Type*}{f:ι→ℂ→ℂ}{w:ι→ℂ}(s:Finset ι)
    (h:∀i∈s,HasDerivAt (f i) (f i 0*w i) 0):
    HasDerivAt (fun x:ℂ=>∏i∈s,f i x) ((∏i∈s,f i 0)*(∑i∈s,w i)) 0:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [hasDerivAt_const]
  | insert i s hi ih=>
    have a:=h i (mem_insert_self i s);have b:=ih (fun j hj=>h j (mem_insert_of_mem hj))
    simp_rw [prod_insert hi,sum_insert hi];apply (a.mul b).congr_deriv;ring
def flow {N:ℕ}(z v:Point N)(s:ℂ):Point N:=fun u=>FiniteBethe.wiggle (z u) (v u) s
def noScatteringZero {N:ℕ}(z:Point N):Prop:=∀i j,1-I*(z (high j)/z (low i))≠0 ∧ 1+I*(z (high j)/z (low i))≠0
theorem finite_log_derivative {N:ℕ}(k:ℕ)(z v:Point N)(nz:∀u,z u≠0)(reg:noScatteringZero z)(u:Cartan N):
    HasDerivAt (fun s:ℂ=>multiplicative k (flow z v s) u)
      (multiplicative k z u*(jMatrix (k:ℂ) (G z)).mulVec v u) 0:=by
  have H (i j:Fin N):HasDerivAt (fun s:ℂ=>FiniteBethe.hyper (flow z v s (high j)/flow z v s (low i)))
      (FiniteBethe.hyper (z (high j)/z (low i))*(G z i j*(v (high j)-v (low i)))) 0:=
    flow_pair (nz _) _ _ (reg i j).1 (reg i j).2
  have E:flow z v 0=z:=by funext i;simp [flow,FiniteBethe.wiggle]
  rw [jac_action];cases u with
  | inl i=>
    let F:=fun j:Fin N=>fun s:ℂ=>FiniteBethe.hyper (flow z v s (high j)/flow z v s (low i))
    have h:=flow_prod (f:=F) (w:=fun j=>G z i j*(v (high j)-v (low i))) univ (fun j _=>by simpa only [F,E] using H i j)
    apply ((flow_power (z (low i)) (v (low i)) k).mul h).congr_deriv
    simp only [F,E,FiniteBethe.wiggle,mul_zero,zero_mul,Complex.exp_zero,mul_one,multiplicative,tangent,low];ring
  | inr j=>
    let F:=fun i:Fin N=>fun s:ℂ=>FiniteBethe.hyper (flow z v s (high j)/flow z v s (low i))
    have h:=flow_prod (f:=F) (w:=fun i=>G z i j*(v (high j)-v (low i))) univ (fun i _=>by simpa only [F,E] using H i j)
    apply ((flow_power (z (high j)) (v (high j)) k).mul h).congr_deriv
    simp only [F,E,FiniteBethe.wiggle,mul_zero,zero_mul,Complex.exp_zero,mul_one,multiplicative,tangent,high];ring
#print axioms finite_log_derivative
end AdS4CFT3.Twisted.AlgebraicBethe
