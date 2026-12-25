import AdS4CFT3.TwistedABJMActualWilsonCharacterProjection
import AdS4CFT3.TwistedABJMActualAllGenusAbsolutePressureGap
import AdS4CFT3.TwistedABJMActualRelativeDeterminantParseval
/-! # Opposite-charge genuine Wilson pairing has no physical radical

A charged observable has zero individual full index if its center
character is incompatible. This is a selection rule, not a zero
operator. On the actual finite active spectrum, every charge-q
equivariant function has an opposite-charge Wilson partner
proportional to its conjugate divided by the actual nonzero orbital
weight. Each block weight is center-invariant. Thus the genuine
physical bilinear index pairing of opposite-charge observables can
be made equal to the sum of squared point values, and is
nondegenerate across the matching actual charged sectors. This is
not a statement that the physical twisted index is a positive norm
on general same-charge functions.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset MvPolynomial
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem actual_signed_trace_polynomial_has_declared_charge(q:ℤ)
    (P:ActualSignedTracePolynomial N)
    (D:∀d,P.coeff d≠0→(k:ℤ)∣signedWindingMonomialCharge d-q):
    actualCenterObservableHasCharge q (actualSignedTraceEvaluation (N:=N) (k:=k) (τ:=τ) (Y:=Y) P):=by
  intro b o
  let v:=actualRelativeDetWilsonCoordinates o
  have E(d:RelativeDetWilsonLabel N→₀ℕ)(hd:d∈P.support):
      (b.val:ℂ)^signedWindingMonomialCharge d=(b.val:ℂ)^q:=by
    obtain ⟨m,M⟩:=D d (mem_support_iff.mp hd)
    have R:(b.val:ℂ)^(signedWindingMonomialCharge d-q)=1:=by
      rw [M,zpow_mul,zpow_natCast,actual_center_root_phase,one_zpow]
    rw [sub_eq_add_neg,zpow_add₀ (Units.ne_zero b.val),zpow_neg,←div_eq_mul_inv] at R
    exact (div_eq_one_iff_eq (zpow_ne_zero _ (Units.ne_zero b.val))).mp R
  change MvPolynomial.eval (actualRelativeDetWilsonCoordinates (b•o)) P=
    (b.val:ℂ)^q*MvPolynomial.eval v P
  rw [MvPolynomial.eval_eq,MvPolynomial.eval_eq,mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [signed_winding_monomial_center_factor,E d hd]
  ring

theorem actual_charged_wilson_incompatible_stabilizer_zero
    (q:ℤ)(F:ActualTraceOrbit N k τ Y→ℂ)(C:actualCenterObservableHasCharge q F)
    (o:ActualTraceOrbit N k τ Y)(b:rootsOfUnity k ℂ)(S:b•o=o)(D:(b.val:ℂ)^q≠1):
    F o=0:=by
  have E:=C b o
  rw [S] at E
  have Z:((b.val:ℂ)^q-1)*F o=0:=by linear_combination -E
  exact (mul_eq_zero.mp Z).resolve_left (sub_ne_zero.mpr D)

theorem actual_charged_wilson_positive_pair_partner(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (q:ℤ)(F:ActualTraceOrbit N k τ Y→ℂ)(C:actualCenterObservableHasCharge q F):
    letI:Fintype (ActualTraceOrbit N k τ Y):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
    ∃P:ActualSignedTracePolynomial N,
      (∀d,P.coeff d≠0→(k:ℤ)∣signedWindingMonomialCharge d+q)∧
      actualAllGenusInsertedIndex g n Bn ny B H (fun o=>F o*actualSignedTraceEvaluation P o)
        =((∑o:ActualTraceOrbit N k τ Y,‖F o‖^2:ℝ):ℂ):=by
  let X:=ActualTraceOrbit N k τ Y
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let G:X→ℂ:=fun o=>conj (F o)/w o
  have nz(o:X):w o≠0:=original_active_all_genus_orbital_weight_nonzero ny B HL g n Bn o
  have Gcharge:actualCenterObservableHasCharge (-q) G:=by
    intro b o
    have W:w (b•o)=w o:=actual_center_orbital_weight (Units.ne_zero b.val)
      (actual_center_root_phase b) g n Bn ny B o
    change conj (F (b•o))/w (b•o)=(b.val:ℂ)^(-q)*(conj (F o)/w o)
    rw [C b o,W,map_mul,map_zpow₀,←Complex.inv_eq_conj (actual_determinant_label_norm hk b),
      inv_zpow,←zpow_neg,mul_div_assoc]
  obtain ⟨P,S,E⟩:=actual_charged_winding_polynomial_onto hk ny B (-q) G Gcharge
  refine ⟨P,?_,?_⟩
  · intro d nd
    simpa only [sub_neg_eq_add] using S d nd
  · unfold actualAllGenusInsertedIndex
    change (∑o:X,(F o*actualSignedTraceEvaluation P o)*w o)=_
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro o _
    rw [congrFun E o]
    change F o*(conj (F o)/w o)*w o=((‖F o‖^2:ℝ):ℂ)
    rw [←mul_div_assoc,div_mul_cancel₀ _ (nz o),Complex.mul_conj',Complex.ofReal_pow]

theorem actual_charged_wilson_opposite_pairing_nondegenerate(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (q:ℤ)(F:ActualTraceOrbit N k τ Y→ℂ)(C:actualCenterObservableHasCharge q F):
    (∀P:ActualSignedTracePolynomial N,
      (∀d,P.coeff d≠0→(k:ℤ)∣signedWindingMonomialCharge d+q)→
      actualAllGenusInsertedIndex g n Bn ny B H (fun o=>F o*actualSignedTraceEvaluation P o)=0)↔F=0:=by
  constructor
  · intro A
    letI:Fintype (ActualTraceOrbit N k τ Y):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
    obtain ⟨P,G,E⟩:=actual_charged_wilson_positive_pair_partner hk g n Bn ny B HL q F C
    rw [A P G] at E
    have V:(∑o:ActualTraceOrbit N k τ Y,‖F o‖^2)=0:=by exact_mod_cast E.symm
    funext o
    have Z:‖F o‖^2=0:=(sum_eq_zero_iff_of_nonneg (fun x _=>sq_nonneg ‖F x‖)).mp V o (mem_univ _)
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero Z)
  · rintro rfl P _
    unfold actualAllGenusInsertedIndex
    simp

#print axioms actual_signed_trace_polynomial_has_declared_charge
#print axioms actual_charged_wilson_incompatible_stabilizer_zero
#print axioms actual_charged_wilson_positive_pair_partner
#print axioms actual_charged_wilson_opposite_pairing_nondegenerate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
