import AdS4CFT3.TwistedABJMActualSignedWindingCenterProjection
import AdS4CFT3.TwistedABJMActualSignedWindingInterpolation
/-! # All physical center-character sectors of the actual Wilson algebra

The neutral projection is the q=0 case of a complete graded
projection. For any integer winding character q, keep exactly those
monomials whose total signed winding equals q modulo k. Its value
on every original active orbit is the actual finite character-weighted
center average. Every genuine equivariant function on the complete
finite original active Weyl spectrum is then represented by true
signed winding polynomials of that character. This identifies the
physical localized charged observables, including nontrivial
characters whose individual full trace vanishes by center selection.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset MvPolynomial
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualSignedTraceCharacterProjection(k:ℕ)(q:ℤ)
    (P:ActualSignedTracePolynomial N):ActualSignedTracePolynomial N:=
  ∑d∈P.support.filter (fun d=>(k:ℤ)∣signedWindingMonomialCharge d-q),
    MvPolynomial.monomial d (P.coeff d)

theorem actual_signed_trace_character_projection_support
    (q:ℤ)(P:ActualSignedTracePolynomial N)
    {d:RelativeDetWilsonLabel N→₀ℕ}(D:¬(k:ℤ)∣signedWindingMonomialCharge d-q):
    (actualSignedTraceCharacterProjection k q P).coeff d=0:=by
  unfold actualSignedTraceCharacterProjection
  rw [coeff_sum]
  apply sum_eq_zero
  intro e he
  have E:e≠d:=fun H=>D (H ▸ (mem_filter.mp he).2)
  simp [coeff_monomial,E,Ne.symm E]

theorem actual_signed_trace_character_projection_eval(hk:0<k)(q:ℤ)
    (P:ActualSignedTracePolynomial N)(o:ActualTraceOrbit N k τ Y):
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    MvPolynomial.eval (actualRelativeDetWilsonCoordinates o) (actualSignedTraceCharacterProjection k q P)=
      (∑b:rootsOfUnity k ℂ,(b.val:ℂ)^(-q)*MvPolynomial.eval (actualRelativeDetWilsonCoordinates (b•o)) P)/(k:ℂ):=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let v:=actualRelativeDetWilsonCoordinates o
  unfold actualSignedTraceCharacterProjection
  rw [map_sum]
  simp_rw [MvPolynomial.eval_monomial]
  rw [sum_filter]
  symm
  calc
    _=(∑b:rootsOfUnity k ℂ,∑d∈P.support,(b.val:ℂ)^(signedWindingMonomialCharge d-q)*
        (P.coeff d*∏i∈d.support,v i^d i))/(k:ℂ):=by
      congr 1
      apply sum_congr rfl
      intro b _
      rw [MvPolynomial.eval_eq,mul_sum]
      apply sum_congr rfl
      intro d _
      rw [signed_winding_monomial_center_factor,sub_eq_add_neg,zpow_add₀ (Units.ne_zero b.val)]
      ring
    _=(∑d∈P.support,(∑b:rootsOfUnity k ℂ,(b.val:ℂ)^(signedWindingMonomialCharge d-q))*
        (P.coeff d*∏i∈d.support,v i^d i))/(k:ℂ):=by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro d _
      rw [sum_mul]
    _=_:=by
      rw [sum_div]
      apply sum_congr rfl
      intro d _
      rw [signed_center_character_sum hk]
      by_cases D:(k:ℤ)∣signedWindingMonomialCharge d-q
      · rw [if_pos D,if_pos D,mul_comm (k:ℂ),mul_div_cancel_right₀ _ (by exact_mod_cast hk.ne')]
        rfl
      · rw [if_neg D,if_neg D,zero_mul,zero_div]

def actualCenterObservableHasCharge(q:ℤ)(F:ActualTraceOrbit N k τ Y→ℂ):Prop:=
  ∀(b:rootsOfUnity k ℂ)(o:ActualTraceOrbit N k τ Y),F (b•o)=(b.val:ℂ)^q*F o

theorem actual_charged_winding_polynomial_onto(hk:0<k)
    (ny:∀b,Y b≠0)(B:balanced Y)(q:ℤ)
    (F:ActualTraceOrbit N k τ Y→ℂ)(C:actualCenterObservableHasCharge q F):
    ∃P:ActualSignedTracePolynomial N,
      (∀d,P.coeff d≠0→(k:ℤ)∣signedWindingMonomialCharge d-q)∧
      actualSignedTraceEvaluation P=F:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  obtain ⟨Q,E⟩:=actual_signed_winding_polynomials_onto ny B F
  refine ⟨actualSignedTraceCharacterProjection k q Q,?_,?_⟩
  · intro d nz
    by_contra D
    exact nz (actual_signed_trace_character_projection_support q Q D)
  · funext o
    change MvPolynomial.eval (actualRelativeDetWilsonCoordinates o)
      (actualSignedTraceCharacterProjection k q Q)=F o
    rw [actual_signed_trace_character_projection_eval hk]
    have H(b:rootsOfUnity k ℂ):(b.val:ℂ)^(-q)*MvPolynomial.eval
        (actualRelativeDetWilsonCoordinates (b•o)) Q=F o:=by
      change (b.val:ℂ)^(-q)*actualSignedTraceEvaluation Q (b•o)=F o
      rw [congrFun E (b•o),C b o,←mul_assoc,←zpow_add₀ (Units.ne_zero b.val),
        neg_add_cancel,zpow_zero,one_mul]
    simp_rw [H]
    rw [sum_const,card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity,nsmul_eq_mul,
      mul_comm (k:ℂ),mul_div_cancel_right₀ _ (by exact_mod_cast hk.ne')]

#print axioms actual_signed_trace_character_projection_eval
#print axioms actual_charged_winding_polynomial_onto
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
