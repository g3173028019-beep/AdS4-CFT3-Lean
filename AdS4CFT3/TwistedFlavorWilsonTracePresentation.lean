import AdS4CFT3.TwistedFlavorWilsonNewton
import AdS4CFT3.TwistedFlavorExteriorWilsonFrobenius
import Mathlib.Algebra.MvPolynomial.Monad
/-! # Generation by the first N honest winding loops at each ABJM node
We explicitly substitute finite Newton polynomials into the exterior
Wilson presentation. In particular, neither exterior representations
as independent generators nor negative winding insertions are needed
to interpolate any observable on the regular, active Weyl support. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.ExteriorWilson
open Complex Finset Set Abelian Physical
abbrev TraceInsertion (N:ℕ):=MvPolynomial (Cartan N) ℂ

def nodePoly {N:ℕ}(j:Fin (N+1)):MvPolynomial (Fin N) ℂ:=
  (universal_newton_polynomial (N:=N) j.val (by omega)).choose

theorem nodePoly_eq {N:ℕ}(j:Fin (N+1))(x:Fin N→ℂ):
    MvPolynomial.eval (firstTraces x) (nodePoly j)=exterior x j.val:=
  (universal_newton_polynomial (N:=N) j.val (by omega)).choose_spec x

def replaceCharacter {N:ℕ}:Cartan (N+1)→TraceInsertion N:=
  Sum.elim (fun j=>MvPolynomial.rename low (nodePoly j)) (fun j=>MvPolynomial.rename high (nodePoly j))

def traceAt {N:ℕ}(z:Point N):Cartan N→ℂ:=
  Sum.elim (fun i=>lowerWilson ((i.val+1:ℕ):ℤ) z) (fun i=>upperWilson ((i.val+1:ℕ):ℤ) z)

theorem evaluate_replacement {N:ℕ}(z:Point N)(j:Cartan (N+1)):
    MvPolynomial.eval (traceAt z) (replaceCharacter j)=exteriorAt z j:=by
  cases j with
  | inl j=>
    change MvPolynomial.eval (traceAt z) (MvPolynomial.rename low (nodePoly j))=exterior (z∘low) j.val
    rw [MvPolynomial.eval_rename]
    have e:traceAt z∘low=firstTraces (z∘low):=by
      funext i;simp only [traceAt,low,Function.comp_apply,Sum.elim_inl,lowerWilson,firstTraces,windingTrace,zpow_natCast]
    rw [e,nodePoly_eq]
  | inr j=>
    change MvPolynomial.eval (traceAt z) (MvPolynomial.rename high (nodePoly j))=exterior (z∘high) j.val
    rw [MvPolynomial.eval_rename]
    have e:traceAt z∘high=firstTraces (z∘high):=by
      funext i;simp only [traceAt,high,Function.comp_apply,Sum.elim_inr,upperWilson,firstTraces,windingTrace,zpow_natCast]
    rw [e,nodePoly_eq]

def newtonSubstitution {N:ℕ}:Insertion N→ₐ[ℂ] TraceInsertion N:=MvPolynomial.aeval replaceCharacter
theorem genuine_substitution {N:ℕ}(P:Insertion N)(z:Point N):
    MvPolynomial.eval (traceAt z) (newtonSubstitution P)=MvPolynomial.eval (exteriorAt z) P:=by
  change MvPolynomial.aeval (traceAt z) (MvPolynomial.aeval replaceCharacter P)=MvPolynomial.aeval (exteriorAt z) P
  rw [MvPolynomial.comp_aeval_apply]
  have eq:(fun i=>MvPolynomial.aeval (traceAt z) (replaceCharacter i))=exteriorAt z:=funext (evaluate_replacement z)
  rw [eq]

def traceEvaluation {N k:ℕ}{τ:ℂ}{Y:Four}:TraceInsertion N→+*(Orbit N k τ Y→ℂ):=
  RingHom.pi (fun q=>MvPolynomial.eval (windingCoordinates q))

theorem physical_trace_polynomial {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)(f:Orbit N k τ Y→ℂ):
    traceEvaluation (newtonSubstitution (observablePolynomial hk yn f))=f:=by
  funext q
  change MvPolynomial.eval (traceAt (rep q)) (newtonSubstitution (observablePolynomial hk yn f))=f q
  rw [genuine_substitution,←actual_evaluation,every_localized_observable]
theorem trace_evaluation_onto {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):
    Function.Surjective (@traceEvaluation N k τ Y):=
  fun f=>⟨newtonSubstitution (observablePolynomial hk yn f),physical_trace_polynomial hk yn f⟩

/-- A presentation of the localized protected function algebra by
twice N multiply-wound fundamental loops, modulo their actual
physical vanishing ideal. -/
def finite_winding_presentation {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):
    (TraceInsertion N ⧸ RingHom.ker (@traceEvaluation N k τ Y))≃+*(Orbit N k τ Y→ℂ):=
  RingHom.quotientKerEquivOfSurjective (f:=@traceEvaluation N k τ Y) (trace_evaluation_onto hk yn)

#print axioms genuine_substitution
#print axioms physical_trace_polynomial
#print axioms finite_winding_presentation
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.ExteriorWilson

