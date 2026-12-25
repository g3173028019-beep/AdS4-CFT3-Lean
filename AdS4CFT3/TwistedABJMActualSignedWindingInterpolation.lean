import AdS4CFT3.TwistedABJMActualSignedWindingSeparation
/-! # Every function on the actual regular Bethe spectrum is a Wilson polynomial

Because the signed first-N trace coordinate map distinguishes original
active Weyl vacua, finite interpolation gives every function on that
particular physical spectrum. The polynomials constructed here may
depend on the finite spectrum and are not uniformly controlled in rank.
The result concerns the localized regular Bethe algebra, not a claim
about nonprotected operator products or the entire CFT Hilbert space. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset MvPolynomial
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

abbrev ActualTraceOrbit(N k:ℕ)(τ:ℂ)(Y:Flavors):=Quotient (activeWeylSetoid N k τ Y)

abbrev ActualSignedTracePolynomial(N:ℕ):=MvPolynomial (RelativeDetWilsonLabel N) ℂ

def actualSignedTraceEvaluation:
    ActualSignedTracePolynomial N→+*(ActualTraceOrbit N k τ Y→ℂ):=
  RingHom.pi (fun o=>MvPolynomial.eval (actualRelativeDetWilsonCoordinates o))

theorem actual_signed_trace_separator (p q:ActualTraceOrbit N k τ Y)(ne:p≠q):
    ∃i:RelativeDetWilsonLabel N,
      actualRelativeDetWilsonCoordinates p i≠actualRelativeDetWilsonCoordinates q i:=by
  by_contra h
  push_neg at h
  exact ne (actual_signed_winding_coordinates_separate (funext h))

def actualTraceSeparatingCoordinate(p q:ActualTraceOrbit N k τ Y)(ne:p≠q):
    RelativeDetWilsonLabel N:=(actual_signed_trace_separator p q ne).choose

def actualTraceDeltaFactor(p q:ActualTraceOrbit N k τ Y):ActualSignedTracePolynomial N:=
  if E:p=q then 1 else
    let i:=actualTraceSeparatingCoordinate p q E
    C ((actualRelativeDetWilsonCoordinates p i-actualRelativeDetWilsonCoordinates q i)⁻¹)*
      (X i-C (actualRelativeDetWilsonCoordinates q i))

theorem actual_trace_delta_factor_at_source(p q:ActualTraceOrbit N k τ Y):
    actualSignedTraceEvaluation (actualTraceDeltaFactor p q) p=1:=by
  unfold actualTraceDeltaFactor
  split_ifs with E
  · exact congrFun (map_one actualSignedTraceEvaluation) p
  let i:=actualTraceSeparatingCoordinate p q E
  have nz:actualRelativeDetWilsonCoordinates p i-actualRelativeDetWilsonCoordinates q i≠0:=
    sub_ne_zero.mpr (actual_signed_trace_separator p q E).choose_spec
  change MvPolynomial.eval (actualRelativeDetWilsonCoordinates p)
    (C ((actualRelativeDetWilsonCoordinates p i-actualRelativeDetWilsonCoordinates q i)⁻¹)*
      (X i-C (actualRelativeDetWilsonCoordinates q i)))=1
  rw [map_mul,eval_C,map_sub,eval_X,eval_C,inv_mul_cancel₀ nz]

theorem actual_trace_delta_factor_at_target(p q:ActualTraceOrbit N k τ Y)(ne:p≠q):
    actualSignedTraceEvaluation (actualTraceDeltaFactor p q) q=0:=by
  rw [actualTraceDeltaFactor,dif_neg ne]
  let i:=actualTraceSeparatingCoordinate p q ne
  change MvPolynomial.eval (actualRelativeDetWilsonCoordinates q)
    (C ((actualRelativeDetWilsonCoordinates p i-actualRelativeDetWilsonCoordinates q i)⁻¹)*
      (X i-C (actualRelativeDetWilsonCoordinates q i)))=0
  rw [map_mul,eval_C,map_sub,eval_X,eval_C,sub_self,mul_zero]

def actualTracePointProjector(ny:∀b,Y b≠0)(B:balanced Y)(p:ActualTraceOrbit N k τ Y):
    ActualSignedTracePolynomial N:=
  letI:Fintype (ActualTraceOrbit N k τ Y):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  ∏q:ActualTraceOrbit N k τ Y,actualTraceDeltaFactor p q

theorem actual_trace_point_projector_eval(ny:∀b,Y b≠0)(B:balanced Y)(p q:ActualTraceOrbit N k τ Y):
    actualSignedTraceEvaluation (actualTracePointProjector ny B p) q=if q=p then 1 else 0:=by
  letI:Fintype (ActualTraceOrbit N k τ Y):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  unfold actualTracePointProjector
  rw [map_prod,Finset.prod_apply]
  change (∏r:ActualTraceOrbit N k τ Y,actualSignedTraceEvaluation (actualTraceDeltaFactor p r) q)=_
  by_cases E:q=p
  · subst q
    simp_rw [actual_trace_delta_factor_at_source]
    simp
  · rw [if_neg E]
    exact prod_eq_zero (mem_univ q) (actual_trace_delta_factor_at_target p q (Ne.symm E))

theorem actual_signed_winding_polynomials_onto(ny:∀b,Y b≠0)(B:balanced Y):
    Function.Surjective (actualSignedTraceEvaluation (N:=N) (k:=k) (τ:=τ) (Y:=Y)):=by
  letI:Fintype (ActualTraceOrbit N k τ Y):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  intro f
  refine ⟨∑p:ActualTraceOrbit N k τ Y,C (f p)*actualTracePointProjector ny B p,?_⟩
  funext q
  rw [map_sum,Finset.sum_apply]
  change (∑p:ActualTraceOrbit N k τ Y,actualSignedTraceEvaluation (C (f p)*actualTracePointProjector ny B p) q)=_
  simp_rw [map_mul,Pi.mul_apply,actual_trace_point_projector_eval]
  have E(p:ActualTraceOrbit N k τ Y):actualSignedTraceEvaluation (C (f p)) q=f p:=
    MvPolynomial.eval_C _
  simp_rw [E]
  calc
    _=f q*(if q=q then 1 else 0):=by
      apply sum_eq_single q
      · intro p _ ne
        rw [if_neg ne.symm,mul_zero]
      · intro H
        exact False.elim (H (mem_univ _))
    _=_:=by simp

#print axioms actual_trace_point_projector_eval
#print axioms actual_signed_winding_polynomials_onto
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
