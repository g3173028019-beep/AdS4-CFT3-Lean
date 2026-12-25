import AdS4CFT3.TwistedFlavorExteriorWilsonSpectrum
import AdS4CFT3.TwistedFlavorFullWilsonSelection
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
/-! # Finite-rank Newton reduction of genuine ABJM Wilson loops
The antisymmetric p-box loop can be recovered, without taking roots,
from the first p positive winding traces at its own gauge node. The
coefficients are universal, depend neither on the flavor point nor the
localization chamber, and work with coincident eigenvalues as well. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.ExteriorWilson
open Complex Finset Set Abelian Physical

def windingTrace {N:ℕ}(x:Fin N→ℂ)(d:ℕ):ℂ:=∑i:Fin N,x i^d
def firstTraces {N:ℕ}(x:Fin N→ℂ)(i:Fin N):ℂ:=windingTrace x (i.val+1)

theorem newton_exterior {N:ℕ}(x:Fin N→ℂ)(p:ℕ):
    (p:ℂ)*exterior x p=(-1:ℂ)^(p+1)*
       ∑a∈(antidiagonal p).filter (fun a:ℕ×ℕ=>a.1<p),(-1:ℂ)^a.1*exterior x a.1*windingTrace x a.2:=by
  have e:=congrArg (MvPolynomial.eval x) (MvPolynomial.mul_esymm_eq_sum (Fin N) ℂ p)
  simpa only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,MvPolynomial.esymm,
    MvPolynomial.psum,map_prod,MvPolynomial.eval_X,exterior,windingTrace] using e

theorem trace_reconstructs_exterior {N:ℕ}{x y:Fin N→ℂ}(equal:firstTraces x=firstTraces y)
    (p:ℕ)(rank:p≤N):exterior x p=exterior y p:=by
  induction p using Nat.strong_induction_on with
  | ind p ih=>
    by_cases z:p=0
    · subst p;simp [exterior]
    apply mul_left_cancel₀ (show (p:ℂ)≠0 by exact_mod_cast z)
    rw [newton_exterior,newton_exterior]
    apply congrArg _;apply sum_congr rfl
    intro a ha
    obtain ⟨anti,lt⟩:=mem_filter.mp ha
    have sum:=mem_antidiagonal.mp anti
    have v:=ih a.1 lt (by omega)
    let j:Fin N:=⟨a.2-1,by omega⟩
    have k:=congrFun equal j
    change windingTrace x (a.2-1+1)=windingTrace y (a.2-1+1) at k
    rw [show a.2-1+1=a.2 by omega] at k;rw [v,k]

def newtonVariable (N j:ℕ):MvPolynomial (Fin N) ℂ:=
  if pos:0<j ∧ j≤N then MvPolynomial.X ⟨j-1,by omega⟩ else 0
theorem eval_newton_variable {N j:ℕ}(x:Fin N→ℂ)(pos:0<j ∧ j≤N):
    MvPolynomial.eval (firstTraces x) (newtonVariable N j)=windingTrace x j:=by
  rw [newtonVariable,dif_pos pos,MvPolynomial.eval_X];unfold firstTraces;change windingTrace x (j-1+1)=windingTrace x j;rw [show j-1+1=j by omega]

/-- Universal trace polynomial for each antisymmetric representation.
The recursion only divides by the positive exterior rank, not by
discriminants of eigenvalues or the partition function. -/
theorem universal_newton_polynomial {N:ℕ}(p:ℕ)(rank:p≤N):
    ∃P:MvPolynomial (Fin N) ℂ,∀x:Fin N→ℂ,MvPolynomial.eval (firstTraces x) P=exterior x p:=by
  induction p using Nat.strong_induction_on with
  | ind p ih=>
    by_cases zero:p=0
    · subst p;exact ⟨1,by intro x;simp [exterior]⟩
    let poly(i:ℕ):MvPolynomial (Fin N) ℂ:=if lt:i<p then (ih i lt (by omega)).choose else 0
    have prev (i:ℕ)(lt:i<p)(x:Fin N→ℂ):MvPolynomial.eval (firstTraces x) (poly i)=exterior x i:=by
      dsimp only [poly];rw [dif_pos lt];exact (ih i lt (by omega)).choose_spec x
    let s:Finset (ℕ×ℕ):=(antidiagonal p).filter (fun a:ℕ×ℕ=>a.1<p)
    let Q:=∑a∈s,MvPolynomial.C ((-1:ℂ)^a.1)*poly a.1*newtonVariable N a.2
    refine ⟨MvPolynomial.C ((p:ℂ)⁻¹*(-1)^(p+1))*Q,?_⟩
    intro x
    have evaluate:MvPolynomial.eval (firstTraces x) Q=∑a∈s,(-1:ℂ)^a.1*exterior x a.1*windingTrace x a.2:=by
      unfold Q;rw [map_sum];apply sum_congr rfl;intro a ha
      obtain ⟨anti,lt⟩:=mem_filter.mp ha;have eq:=mem_antidiagonal.mp anti
      rw [map_mul,map_mul,MvPolynomial.eval_C,prev _ lt,eval_newton_variable _ (by omega)]
    rw [map_mul,MvPolynomial.eval_C,evaluate,mul_assoc,←newton_exterior]
    rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast zero: (p:ℂ)≠0),one_mul]

def windingCoordinates {N k:ℕ}{τ:ℂ}{Y:Four}(q:Orbit N k τ Y):Cartan N→ℂ:=
  Sum.elim (fun i=>lowerWilson ((i.val+1:ℕ):ℤ) (rep q)) (fun i=>upperWilson ((i.val+1:ℕ):ℤ) (rep q))

theorem first_genuine_windings_separate {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):
    Function.Injective (windingCoordinates (N:=N) (k:=k) (τ:=τ) (Y:=Y)):=by
  intro p q eq;apply actual_characters_separate hk yn;funext label
  have lo:firstTraces (rep p∘low)=firstTraces (rep q∘low):=by
    funext i;have h:=congrFun eq (low i)
    simpa only [windingCoordinates,low,Sum.elim_inl,lowerWilson,zpow_natCast,firstTraces,windingTrace,Function.comp_apply] using h
  have hi:firstTraces (rep p∘high)=firstTraces (rep q∘high):=by
    funext i;have h:=congrFun eq (high i)
    simpa only [windingCoordinates,high,Sum.elim_inr,upperWilson,zpow_natCast,firstTraces,windingTrace,Function.comp_apply] using h
  cases label with
  | inl i=>exact trace_reconstructs_exterior lo i.val (by omega)
  | inr i=>exact trace_reconstructs_exterior hi i.val (by omega)

#print axioms newton_exterior
#print axioms universal_newton_polynomial
#print axioms first_genuine_windings_separate
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.ExteriorWilson
