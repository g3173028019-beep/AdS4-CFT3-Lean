import AdS4CFT3.TwistedBetheFinite
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
/-! # Actual finite-rank ABJM Bethe system as 2N complex polynomial equations
At equal fugacities yₐ=i, all rational equations in the two N-tuples are
cleared on the explicitly stated open holonomy locus. The total degree of
*each* equation is ≤2N+k. No root-count or large-rank assumption is used. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset MvPolynomial
abbrev Cartan (N:ℕ):=Sum (Fin N) (Fin N)
abbrev Point (N:ℕ):=Cartan N→ℂ
abbrev Poly (N:ℕ):=MvPolynomial (Cartan N) ℂ
def low {N:ℕ}(i:Fin N):Cartan N:=Sum.inl i
def high {N:ℕ}(j:Fin N):Cartan N:=Sum.inr j
def xp {N:ℕ}(i:Fin N):Poly N:=X (low i)
def yp {N:ℕ}(j:Fin N):Poly N:=X (high j)
def linear {N:ℕ}(b:Bool)(i j:Fin N):Poly N:=if b then xp i+C I*yp j else xp i-C I*yp j
def armP {N:ℕ}(b:Bool)(u:Cartan N):Poly N:=match u with
  | .inl i=>∏j,linear b i j^2
  | .inr j=>∏i,linear b i j^2
def equation (N k:ℕ)(u:Cartan N):Poly N:=X u^k*armP false u-armP true u
def pair {N:ℕ}(b:Bool)(z:Point N)(i j:Fin N):ℂ:=if b then z (low i)+I*z (high j) else z (low i)-I*z (high j)
def prodArm {N:ℕ}(b:Bool)(z:Point N)(u:Cartan N):ℂ:=match u with
  | .inl i=>∏j,pair b z i j^2
  | .inr j=>∏i,pair b z i j^2
def multiplicative {N:ℕ}(k:ℕ)(z:Point N)(u:Cartan N):ℂ:=z u^k*(match u with
  | .inl i=>∏j,FiniteBethe.hyper (z (high j)/z (low i))
  | .inr j=>∏i,FiniteBethe.hyper (z (high j)/z (low i)))
def regular {N:ℕ}(z:Point N):Prop:=(∀u,z u≠0) ∧ (∀i j,pair true z i j≠0)
def zeroSet (N k:ℕ):Set (Point N):={z|∀u,eval z (equation N k u)=0}
def solutionSet (N k:ℕ):Set (Point N):={z|∀u,multiplicative k z u=1}
theorem degree_linear {N:ℕ}(b:Bool)(i j:Fin N):(linear b i j).totalDegree≤1:=by
  have h:(C I*yp j:Poly N).totalDegree≤1:=by
    have e:=totalDegree_mul (C I:Poly N) (yp j);simpa [yp] using e
  cases b
  · exact (totalDegree_sub _ _).trans (max_le (by simp [xp]) h)
  · exact (totalDegree_add _ _).trans (max_le (by simp [xp]) h)
theorem degree_arm {N:ℕ}(b:Bool)(u:Cartan N):(armP b u).totalDegree≤2*N:=by
  have a (i j:Fin N):(linear b i j^2).totalDegree≤2:=by
    exact (totalDegree_pow _ _).trans (by have h:=degree_linear b i j;omega)
  cases u with
  | inl i=>exact (totalDegree_finsetProd _ _).trans ((sum_le_sum (fun j _=>a i j)).trans_eq (by simp;ring))
  | inr j=>exact (totalDegree_finsetProd _ _).trans ((sum_le_sum (fun i _=>a i j)).trans_eq (by simp;ring))
theorem degree_system (N k:ℕ)(u:Cartan N):(equation N k u).totalDegree≤2*N+k:=by
  unfold equation
  apply (totalDegree_sub _ _).trans;apply max_le
  · apply (totalDegree_mul _ _).trans;rw [totalDegree_X_pow];have e:=degree_arm false u;omega
  · have e:=degree_arm true u;omega
private theorem eval_linear {N:ℕ}(b:Bool)(z:Point N)(i j:Fin N):
    eval z (linear b i j)=pair b z i j:=by cases b <;>simp [linear,xp,yp,pair]
theorem eval_eq {N:ℕ}(k:ℕ)(z:Point N)(u:Cartan N):
    eval z (equation N k u)=z u^k*prodArm false z u-prodArm true z u:=by
  cases u <;>simp [equation,armP,prodArm,eval_linear]
private theorem hyper_pair {N:ℕ}(z:Point N)(i j:Fin N)(hx:z (low i)≠0):
    FiniteBethe.hyper (z (high j)/z (low i))=pair false z i j^2/pair true z i j^2:=by
  unfold pair FiniteBethe.hyper;simp only [ite_true,ite_false,Bool.false_eq_true]
  rw [show 1-I*(z (high j)/z (low i))=(z (low i)-I*z (high j))/z (low i) by field_simp,
    show 1+I*(z (high j)/z (low i))=(z (low i)+I*z (high j))/z (low i) by field_simp,
    div_pow,div_pow,div_div_div_cancel_right₀ (pow_ne_zero 2 hx)]
theorem equation_iff_bethe {N:ℕ}(k:ℕ){z:Point N}(R:regular z)(u:Cartan N):
    eval z (equation N k u)=0 ↔ multiplicative k z u=1:=by
  have he: multiplicative k z u=z u^k*(prodArm false z u/prodArm true z u):=by
    cases u <;>unfold multiplicative prodArm <;>simp_rw [hyper_pair z _ _ (R.1 _),Finset.prod_div_distrib]
  have hn:prodArm true z u≠0:=by cases u <;>apply Finset.prod_ne_zero_iff.mpr <;>intro i _ <;>exact pow_ne_zero _ (R.2 _ _)
  rw [eval_eq,he,sub_eq_zero,←mul_div_assoc,div_eq_iff hn,one_mul]
theorem regular_variety {N k:ℕ}{z:Point N}(h:regular z):z∈zeroSet N k ↔ z∈solutionSet N k:=
  forall_congr' (equation_iff_bethe k h)
#print axioms degree_system
#print axioms regular_variety
end AdS4CFT3.Twisted.AlgebraicBethe
