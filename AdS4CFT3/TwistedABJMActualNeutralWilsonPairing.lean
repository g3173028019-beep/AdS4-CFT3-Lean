import AdS4CFT3.TwistedABJMActualSignedWindingInterpolation
import AdS4CFT3.TwistedABJMActualSignedWindingCenterProjection
import AdS4CFT3.TwistedABJMActualCenterReducedWeightedReality
import AdS4CFT3.TwistedABJMActualAllGenusAbsolutePressureGap
/-! # Full center-reduced genuine Wilson algebra and nondegenerate index pairing

Unlike the smaller determinant-label algebra, all center-neutral
signed Wilson polynomials distinguish every true center block. Every
function on that finite center-reduced spectrum is represented by a
polynomial with no center-charged monomials. Each center block has
strictly positive multiplicity and nonzero physical weight; its
aligned weight sum cannot cancel internally. Hence the complete
center-reduced localized algebra has a nondegenerate bilinear index
pairing for the physical all-genus flux weight, including when the
uninserted partition function is zero. This does not assert a
rank-independent degree bound or a dominance result for a fixed
Wilson insertion. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset MvPolynomial
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualCenterClass(o:ActualTraceOrbit N k τ Y):ActualCenterReducedSpectrum N k τ Y:=
  Quotient.mk (MulAction.orbitRel (rootsOfUnity k ℂ) (ActualTraceOrbit N k τ Y)) o

theorem actual_center_class_smul (b:rootsOfUnity k ℂ)(o:ActualTraceOrbit N k τ Y):
    actualCenterClass (b•o)=actualCenterClass o:=by
  apply Quotient.sound
  exact MulAction.mem_orbit o b

theorem actual_neutral_wilson_center_quotient_onto(hk:0<k)
    (ny:∀b,Y b≠0)(B:balanced Y)(f:ActualCenterReducedSpectrum N k τ Y→ℂ):
    ∃P:ActualSignedTracePolynomial N,
      (∀d,P.coeff d≠0→(k:ℤ)∣signedWindingMonomialCharge d)∧
      ∀o:ActualTraceOrbit N k τ Y,actualSignedTraceEvaluation P o=f (actualCenterClass o):=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  obtain ⟨P,E⟩:=actual_signed_winding_polynomials_onto ny B (fun o=>f (actualCenterClass o))
  refine ⟨actualSignedTraceCenterProjection k P,?_,?_⟩
  · intro d nz
    by_contra D
    exact nz (actual_projected_signed_trace_neutral P D)
  · intro o
    change MvPolynomial.eval (actualRelativeDetWilsonCoordinates o) (actualSignedTraceCenterProjection k P)=_
    rw [actual_signed_trace_center_projection_eval hk]
    have centerEq(b:rootsOfUnity k ℂ):MvPolynomial.eval (actualRelativeDetWilsonCoordinates (b•o)) P=
        f (actualCenterClass o):=by
      change actualSignedTraceEvaluation P (b•o)=_
      rw [congrFun E (b•o),actual_center_class_smul]
    simp_rw [centerEq]
    rw [sum_const,card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity,nsmul_eq_mul]
    rw [mul_comm (k:ℂ),mul_div_cancel_right₀ _ (by exact_mod_cast hk.ne')]

theorem actual_center_reduced_weighted_weight_nonzero
    (ny:∀b,Y b≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (q:ActualCenterReducedSpectrum N k τ Y):
    actualCenterReducedWeightedWeight g n Bn ny B H q≠0:=by
  have C:=actual_center_reduced_multiplicity_positive ny B q
  have W:actualCenterReducedWeight g n Bn ny B H q≠0:=by
    refine Quotient.inductionOn q ?_
    intro o
    exact original_active_all_genus_orbital_weight_nonzero ny B HL g n Bn o
  exact mul_ne_zero (by exact_mod_cast C.ne') W

theorem actual_center_reduced_label_insertion_diagonal
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(f:ActualCenterReducedSpectrum N k τ Y→ℂ):
    letI:Finite (ActualTraceOrbit N k τ Y):=finite_original_active_Weyl_spectrum N k τ ny B
    letI:Fintype (ActualCenterReducedSpectrum N k τ Y):=Fintype.ofFinite _
    actualAllGenusInsertedIndex g n Bn ny B H (fun o=>f (actualCenterClass o))=
      ∑q:ActualCenterReducedSpectrum N k τ Y,f q*actualCenterReducedWeightedWeight g n Bn ny B H q:=by
  let X:=ActualTraceOrbit N k τ Y
  let Q:=ActualCenterReducedSpectrum N k τ Y
  let G:=rootsOfUnity k ℂ
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype X:=Fintype.ofFinite _
  letI:Fintype Q:=Fintype.ofFinite _
  letI (q:Q):Fintype (MulAction.orbit G q.out):=Fintype.ofFinite _
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let F:X→ℂ:=fun o=>f (actualCenterClass o)*w o
  let e:=MulAction.selfEquivSigmaOrbits G X
  unfold actualAllGenusInsertedIndex
  change (∑o:X,F o)=∑q:Q,f q*actualCenterReducedWeightedWeight g n Bn ny B H q
  calc
    _=(∑p:Σ q:Q,MulAction.orbit G q.out,F p.2.val):=(Equiv.sum_comp e.symm F).symm
    _=∑q:Q,∑p:MulAction.orbit G q.out,F p.val:=Fintype.sum_sigma _
    _=_:=by
      apply sum_congr rfl
      intro q _
      have Q0:actualCenterClass q.out=q:=Quotient.out_eq' _
      have E(p:MulAction.orbit G q.out):F p.val=f q*w q.out:=by
        obtain ⟨b,Bb⟩:=p.property
        have W:w p.val=w q.out:=actual_center_block_weights g n Bn ny B H q.out p
        change f (actualCenterClass p.val)*w p.val=_
        rw [W,←Bb,actual_center_class_smul,Q0]
      rw [sum_congr rfl (fun p _=>E p),sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
      conv_rhs=>rw [←Q0]
      change _=f (actualCenterClass q.out)*
        ((Nat.card (MulAction.orbit G q.out):ℂ)*w q.out)
      rw [Q0]
      ring

theorem actual_neutral_wilson_block_projector_weight(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (q:ActualCenterReducedSpectrum N k τ Y):
    ∃P:ActualSignedTracePolynomial N,
      (∀d,P.coeff d≠0→(k:ℤ)∣signedWindingMonomialCharge d)∧
      actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H (actualSignedTraceEvaluation P)=
        actualCenterReducedWeightedWeight g n Bn ny B H q ∧
      actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H (actualSignedTraceEvaluation P)≠0:=by
  letI:Finite (ActualTraceOrbit N k τ Y):=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype (ActualCenterReducedSpectrum N k τ Y):=Fintype.ofFinite _
  obtain ⟨P,G,E⟩:=actual_neutral_wilson_center_quotient_onto hk ny B (fun r=>if r=q then 1 else 0)
  have F:actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H (actualSignedTraceEvaluation P)=
      actualCenterReducedWeightedWeight g n Bn ny B H q:=by
    rw [show actualSignedTraceEvaluation P=(fun o=>if actualCenterClass o=q then 1 else 0) from funext E,
      actual_center_reduced_label_insertion_diagonal (N:=N) (k:=k) (τ:=τ) g n Bn ny B H
        (fun r=>if r=q then 1 else 0)]
    rw [sum_eq_single q]
    · simp
    · intro r _ ne
      simp [ne]
    · intro h
      exact False.elim (h (mem_univ _))
  refine ⟨P,G,F,?_⟩
  rw [F]
  exact actual_center_reduced_weighted_weight_nonzero ny B HL g n Bn q

/-- No radical on the complete center-reduced physical function algebra.
For each nonzero physical observable f, an actual neutral Wilson
polynomial detects it with nonzero indexed two-point pairing. -/
theorem actual_neutral_wilson_pairing_nondegenerate(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (f:ActualCenterReducedSpectrum N k τ Y→ℂ):
    (∀P:ActualSignedTracePolynomial N,
      (∀d,P.coeff d≠0→(k:ℤ)∣signedWindingMonomialCharge d)→
      actualAllGenusInsertedIndex g n Bn ny B H
        (fun o=>f (actualCenterClass o)*actualSignedTraceEvaluation P o)=0)↔f=0:=by
  constructor
  · intro E
    funext q
    letI:Finite (ActualTraceOrbit N k τ Y):=finite_original_active_Weyl_spectrum N k τ ny B
    letI:Fintype (ActualCenterReducedSpectrum N k τ Y):=Fintype.ofFinite _
    obtain ⟨P,G,F⟩:=actual_neutral_wilson_center_quotient_onto hk ny B (fun r=>if r=q then 1 else 0)
    have Q:=E P G
    simp_rw [F] at Q
    rw [show (fun o:ActualTraceOrbit N k τ Y=>f (actualCenterClass o)*
      (if actualCenterClass o=q then 1 else 0))=
        (fun o=> (fun r=>f r*(if r=q then 1 else 0)) (actualCenterClass o)) from rfl,
      actual_center_reduced_label_insertion_diagonal (N:=N) (k:=k) (τ:=τ) g n Bn ny B H
        (fun r=>f r*(if r=q then 1 else 0))] at Q
    rw [sum_eq_single q] at Q
    · simp at Q
      exact Q.resolve_right (actual_center_reduced_weighted_weight_nonzero ny B HL g n Bn q)
    · intro r _ ne
      simp [ne]
    · intro h
      exact False.elim (h (mem_univ _))
  · rintro rfl P _
    unfold actualAllGenusInsertedIndex
    simp

#print axioms actual_neutral_wilson_center_quotient_onto
#print axioms actual_center_reduced_weighted_weight_nonzero
#print axioms actual_neutral_wilson_block_projector_weight
#print axioms actual_neutral_wilson_pairing_nondegenerate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
