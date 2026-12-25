import AdS4CFT3.TwistedABJMActualSignedWindingInterpolation
import AdS4CFT3.TwistedABJMActualLocalizedFrobeniusStructure
/-! # Actual signed Wilson presentation of the previously derived sewing algebra

The actual physical quotient Frobenius algebra already carries the
microscopic sphere trace and handle coproduct. Its coefficients are
functions on nondegenerate characteristic-polynomial vacua. The
signed Wilson trace evaluation on original Weyl representatives
descends through their proved exact equivalence with that quotient,
and is surjective. Thus the actual all-genus sewing algebra is a
quotient of genuine first-N signed holonomy windings by their actual
finite-spectrum vanishing ideal. This is a presentation at fixed rank,
level, and physical chemical data, not a universal quantum ideal.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset MvPolynomial
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualSignedQuotientTraceEvaluation(ny:∀b,Y b≠0)(B:balanced Y):
    ActualSignedTracePolynomial N→+*ActualBetheObservable N k τ Y:=
  RingHom.pi fun c=>MvPolynomial.eval
    (actualRelativeDetWilsonCoordinates ((actualActiveWeylQuotientEquiv ny B).symm c))

theorem actual_signed_quotient_trace_evaluation_onto(ny:∀b,Y b≠0)(B:balanced Y):
    Function.Surjective (actualSignedQuotientTraceEvaluation (N:=N) (k:=k) (τ:=τ) ny B):=by
  intro f
  let e:=actualActiveWeylQuotientEquiv (N:=N) (k:=k) (τ:=τ) ny B
  obtain ⟨P,E⟩:=actual_signed_winding_polynomials_onto ny B (fun o=>f (e o))
  refine ⟨P,?_⟩
  funext c
  change actualSignedTraceEvaluation P (e.symm c)=f c
  rw [congrFun E,e.apply_symm_apply]

def actualSignedWilsonVanishingIdeal(ny:∀b,Y b≠0)(B:balanced Y):
    Ideal (ActualSignedTracePolynomial N):=
  RingHom.ker (actualSignedQuotientTraceEvaluation (k:=k) (τ:=τ) ny B)

def actualSignedWilsonFrobeniusPresentation(ny:∀b,Y b≠0)(B:balanced Y):
    (ActualSignedTracePolynomial N ⧸ actualSignedWilsonVanishingIdeal (N:=N) (k:=k) (τ:=τ) ny B)≃+*
      ActualBetheObservable N k τ Y:=
  RingHom.quotientKerEquivOfSurjective (f:=actualSignedQuotientTraceEvaluation ny B)
    (actual_signed_quotient_trace_evaluation_onto ny B)

theorem actual_signed_wilson_vanishing_ideal_radical(ny:∀b,Y b≠0)(B:balanced Y):
    (actualSignedWilsonVanishingIdeal (N:=N) (k:=k) (τ:=τ) ny B).IsRadical:=by
  intro P M
  obtain ⟨m,hm⟩:=Ideal.mem_radical_iff.mp M
  change actualSignedQuotientTraceEvaluation ny B (P^m)=0 at hm
  change actualSignedQuotientTraceEvaluation (N:=N) (k:=k) (τ:=τ) ny B P=0
  funext c
  have E:=congrFun hm c
  rw [map_pow,Pi.pow_apply,Pi.zero_apply] at E
  exact eq_zero_of_pow_eq_zero E

theorem actual_signed_wilson_sphere_pairing_radical(ny:∀b,Y b≠0)(B:balanced Y)
    (HL:PhysicalHalfLift Y H)(P:ActualSignedTracePolynomial N):
    (∀Q:ActualSignedTracePolynomial N,actualFrobeniusPairing ny B H
      (actualSignedQuotientTraceEvaluation (N:=N) (k:=k) (τ:=τ) ny B P)
      (actualSignedQuotientTraceEvaluation (N:=N) (k:=k) (τ:=τ) ny B Q)=0)↔
    P∈actualSignedWilsonVanishingIdeal (N:=N) (k:=k) (τ:=τ) ny B:=by
  constructor
  · intro E
    change actualSignedQuotientTraceEvaluation (N:=N) (k:=k) (τ:=τ) ny B P=0
    apply actual_frobenius_pairing_nondegenerate ny B HL
    intro f
    obtain ⟨Q,rfl⟩:=actual_signed_quotient_trace_evaluation_onto ny B f
    exact E Q
  · intro E Q
    change actualSignedQuotientTraceEvaluation (N:=N) (k:=k) (τ:=τ) ny B P=0 at E
    rw [E]
    simp [actualFrobeniusPairing,actualSphereTrace]

#print axioms actualSignedWilsonFrobeniusPresentation
#print axioms actual_signed_wilson_sphere_pairing_radical
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
