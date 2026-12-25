import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic
/-! # Rational charge profiles and their large-charge asymptotics
A finite arithmetic expression in the external KK charge defines a rational
function away from finitely many exceptions. The zero-denominator totalization in
Lean is accounted for; no analytic continuation across a singular point is asserted. -/
namespace AdS4CFT3.MellinKKChargeAlgebra
open Polynomial Filter Asymptotics Finset
open scoped Topology
noncomputable section
def Profile (f:ℚ→ℚ):Prop:=∃P Q:ℚ[X], Q≠0 ∧ ∀ᶠ z in atTop,f z=P.eval z/Q.eval z
theorem cn (v:ℚ):Profile (fun _=>v):=⟨C v,1,one_ne_zero,.of_forall (by simp)⟩
theorem var:Profile (fun v=>v):=⟨X,1,one_ne_zero,.of_forall (by simp)⟩
theorem zeroed {f:ℚ→ℚ}(h:∀ᶠ z in atTop,f z=0):Profile f:=
  ⟨0,1,one_ne_zero,h.mono fun z e=>by simpa using e⟩
theorem plus {f g:ℚ→ℚ}(u:Profile f)(v:Profile g):Profile (fun z=>f z+g z):=by
  obtain ⟨P,Q,hQ,e⟩:=u;obtain ⟨R,S,hS,h⟩:=v
  refine ⟨P*S+R*Q,Q*S,mul_ne_zero hQ hS,?_⟩
  filter_upwards [e,h,eventually_atTop_not_isRoot hQ,eventually_atTop_not_isRoot hS] with z a b c d
  simp only [a,b,eval_add,eval_mul];field_simp [show Q.eval z≠0 from c,show S.eval z≠0 from d] <;>ring
theorem times {f g:ℚ→ℚ}(u:Profile f)(v:Profile g):Profile (fun z=>f z*g z):=by
  obtain ⟨P,Q,hQ,e⟩:=u;obtain ⟨R,S,hS,h⟩:=v
  exact ⟨P*R,Q*S,mul_ne_zero hQ hS,(e.and h).mono fun z a=>by simp only [a.1,a.2,eval_mul];ring⟩
theorem minus {f:ℚ→ℚ}(u:Profile f):Profile (fun z=> -f z):=by
  obtain ⟨P,Q,hQ,e⟩:=u;exact ⟨-P,Q,hQ,e.mono fun z a=>by simp only [a,eval_neg];ring⟩
theorem sub {f g:ℚ→ℚ}(u:Profile f)(v:Profile g):Profile (fun z=>f z-g z):=by
  simpa only [sub_eq_add_neg] using plus u (minus v)
theorem inv {f:ℚ→ℚ}(u:Profile f):Profile (fun z=>(f z)⁻¹):=by
  obtain ⟨P,Q,hQ,e⟩:=u;by_cases hP:P=0
  · subst P;apply zeroed;filter_upwards [e] with z h;rw [h];simp
  · exact ⟨Q,P,hP,e.mono fun z a=>by simp only [a,inv_div]⟩
theorem div {f g:ℚ→ℚ}(u:Profile f)(v:Profile g):Profile (fun z=>f z/g z):=by
  simpa only [div_eq_mul_inv] using times u (inv v)
theorem pow {f:ℚ→ℚ}(n:ℕ)(u:Profile f):Profile (fun z=>f z^n):=by
  induction n with
  | zero=>simpa using cn 1
  | succ n ih=>simpa only [pow_succ] using times ih u
theorem sum {ι:Type*}(s:Finset ι)(f:ι→ℚ→ℚ)(h:∀i∈s,Profile (f i)):Profile (fun z=>∑i∈s,f i z):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using cn 0
  | insert a s ha ih=>
    simp only [sum_insert ha];exact plus (h _ (mem_insert_self ..)) (ih fun i hi=>h _ (mem_insert_of_mem hi))
theorem leading {f:ℚ→ℚ}(u:Profile f): (∀ᶠ z in atTop,f z=0) ∨
    ∃c:ℚ,∃d:ℤ,c≠0 ∧ f~[atTop](fun z=>c*z^d):=by
  obtain ⟨P,Q,hQ,e⟩:=u;by_cases hP:P=0
  · subst P;left;filter_upwards [e] with z t;simpa using t
  · right;refine ⟨P.leadingCoeff/Q.leadingCoeff,(P.natDegree:ℤ)-Q.natDegree,
      div_ne_zero (leadingCoeff_ne_zero.mpr hP) (leadingCoeff_ne_zero.mpr hQ),?_⟩
    have eq:f=ᶠ[atTop] (fun z=>P.eval z/Q.eval z):=e
    exact eq.isEquivalent.trans (P.isEquivalent_atTop_div Q)
theorem rigid {f g:ℚ→ℚ}(u:Profile f)(v:Profile g)(h:∃ᶠ z in atTop,f z=g z):f=ᶠ[atTop]g:=by
  have z:=sub u v;obtain ⟨P,Q,q,e⟩:=z;by_cases p:P=0
  · subst P;filter_upwards [e] with v hv;simp only [eval_zero,zero_div,sub_eq_zero] at hv;exact hv
  · exfalso
    obtain ⟨_,⟨eq,⟨k,⟨n,d⟩⟩⟩⟩:=(h.and_eventually (e.and ((eventually_atTop_not_isRoot p).and (eventually_atTop_not_isRoot q)))).exists
    dsimp only at k;rw [eq,sub_self] at k
    exact (div_ne_zero (show _≠0 from n) (show _≠0 from d)) k.symm
#print axioms leading
#print axioms rigid
end
end AdS4CFT3.MellinKKChargeAlgebra
