import AdS4CFT3.MellinOddKKRegularSpinRationalMarks
import Mathlib.Algebra.Polynomial.Eval.Defs
/-!
# Pole-free rational functions on the regular Ward spin ray

This witness records actual polynomial numerator and denominator,
with a nonzero denominator on an explicitly stated physical
spin domain. It permits an exact polynomial certificate for a
rational-function identity without treating a finite set of
numerical samples as a fit. Closure is restricted to operations
whose original denominator is nonzero on that domain.
-/
namespace AdS4CFT3.MellinOddKKRegularRationalDomain
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

def RatOn (B:ℚ) (f:ℚ→ℚ):Prop:=
  ∃P Q:ℚ[X],∀x:ℚ,B≤x→Q.eval x≠0 ∧ f x=P.eval x/Q.eval x

variable {B:ℚ} {f g:ℚ→ℚ}

theorem const (B c:ℚ):RatOn B (fun _=>c):=by
  refine ⟨C c,1,?_⟩
  intro x _
  simp

theorem var (B:ℚ):RatOn B id:=by
  refine ⟨X,1,?_⟩
  intro x _
  simp

theorem congr (F:RatOn B f) (E:∀x:ℚ,B≤x→f x=g x):RatOn B g:=by
  rcases F with ⟨P,Q,H⟩
  exact ⟨P,Q,fun x hx=>⟨(H x hx).1,(E x hx).symm.trans (H x hx).2⟩⟩

theorem restrict (F:RatOn B f) {C:ℚ} (H:B≤C):RatOn C f:=by
  rcases F with ⟨P,Q,E⟩
  exact ⟨P,Q,fun x hx=>E x (H.trans hx)⟩

theorem add (F:RatOn B f) (G:RatOn B g):RatOn B (fun x=>f x+g x):=by
  rcases F with ⟨P,Q,E⟩
  rcases G with ⟨R,S,H⟩
  refine ⟨P*S+R*Q,Q*S,?_⟩
  intro x hx
  have e:=E x hx
  have h:=H x hx
  simp only [eval_add,eval_mul]
  refine ⟨mul_ne_zero e.1 h.1,?_⟩
  rw [e.2,h.2]
  field_simp [e.1,h.1] <;> ring

theorem mul (F:RatOn B f) (G:RatOn B g):RatOn B (fun x=>f x*g x):=by
  rcases F with ⟨P,Q,E⟩
  rcases G with ⟨R,S,H⟩
  refine ⟨P*R,Q*S,?_⟩
  intro x hx
  have e:=E x hx
  have h:=H x hx
  simp only [eval_mul]
  refine ⟨mul_ne_zero e.1 h.1,?_⟩
  rw [e.2,h.2]
  ring

theorem neg (F:RatOn B f):RatOn B (fun x=>-f x):=by
  rcases F with ⟨P,Q,E⟩
  refine ⟨-P,Q,?_⟩
  intro x hx
  have e:=E x hx
  refine ⟨e.1,?_⟩
  simp only [eval_neg,e.2,neg_div]

theorem sub (F:RatOn B f) (G:RatOn B g):RatOn B (fun x=>f x-g x):=by
  exact congr (add F (neg G)) (fun x _=>by ring)

theorem inv (F:RatOn B f) (N:∀x,B≤x→f x≠0):RatOn B (fun x=>(f x)⁻¹):=by
  rcases F with ⟨P,Q,E⟩
  refine ⟨Q,P,?_⟩
  intro x hx
  have e:=E x hx
  have p:P.eval x≠0:=by
    intro Z
    apply N x hx
    rw [e.2,Z,zero_div]
  refine ⟨p,?_⟩
  change (f x)⁻¹=Q.eval x/P.eval x
  rw [e.2,inv_div]

theorem div (F:RatOn B f) (G:RatOn B g) (N:∀x,B≤x→g x≠0):RatOn B (fun x=>f x/g x):=by
  exact congr (mul F (inv G N)) (fun x _=>by ring)

theorem pow (F:RatOn B f) (n:ℕ):RatOn B (fun x=>f x^n):=by
  induction n with
  | zero=>exact congr (const B 1) (by simp)
  | succ n IH=>exact congr (mul IH F) (fun x _=>by rw [pow_succ])

theorem sum {ι:Type*} (s:Finset ι) (f:ι→ℚ→ℚ)
    (F:∀i∈s,RatOn B (f i)):RatOn B (fun x=>∑i∈s,f i x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>exact congr (const B 0) (by simp)
  | @insert i s H IH=>
    have T:=add (F i (mem_insert_self _ _)) (IH (fun j hj=>F j (mem_insert_of_mem hj)))
    exact congr T (fun x _=>by rw [sum_insert H])

theorem prod {ι:Type*} (s:Finset ι) (f:ι→ℚ→ℚ)
    (F:∀i∈s,RatOn B (f i)):RatOn B (fun x=>∏i∈s,f i x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>exact congr (const B 1) (by simp)
  | @insert i s H IH=>
    have T:=mul (F i (mem_insert_self _ _)) (IH (fun j hj=>F j (mem_insert_of_mem hj)))
    exact congr T (fun x _=>by rw [prod_insert H])

theorem shift (F:RatOn B f) (c C:ℚ) (H:B≤C+c):RatOn C (fun x=>f (x+c)):=by
  rcases F with ⟨P,Q,E⟩
  refine ⟨P.comp (X+Polynomial.C c),Q.comp (X+Polynomial.C c),?_⟩
  intro x hx
  have e:=E (x+c) (by linarith)
  simpa only [eval_comp,eval_add,eval_X,eval_C] using e

theorem rising (F:RatOn B f) (n:ℕ):RatOn B (fun x=>poch (f x) n):=by
  induction n with
  | zero=>exact congr (const B 1) (by simp [poch])
  | succ n IH=>
    exact congr (mul (add F (const B n)) IH) (by intro x hx;rfl)

theorem falling (F:RatOn B f) (n:ℕ):RatOn B
    (fun x=>MellinOddKKRegularSpinRationalMarks.fall (f x) n):=by
  unfold MellinOddKKRegularSpinRationalMarks.fall
  exact prod _ _ (fun i _=>sub F (const B i))

theorem certificate (P Q R S:ℚ[X]) (F:∀x,B≤x→Q.eval x≠0 ∧ f x=P.eval x/Q.eval x)
    (G:∀x,B≤x→S.eval x≠0 ∧ g x=R.eval x/S.eval x)
    (E:P*S=R*Q):∀x,B≤x→f x=g x:=by
  intro x hx
  have a:=F x hx
  have b:=G x hx
  rw [a.2,b.2]
  apply (div_eq_div_iff a.1 b.1).2
  simpa only [eval_mul] using congrArg (fun p:ℚ[X]=>p.eval x) E

#print axioms certificate
end
end AdS4CFT3.MellinOddKKRegularRationalDomain
