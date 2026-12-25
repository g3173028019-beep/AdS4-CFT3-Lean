import AdS4CFT3.TwistedABJMActualNeutralWilsonPairing
/-! # Actual center-neutral Wilson insertion attains the absolute orbital budget

Every finite original active center block has a constant nonzero
weight. Its conjugate phase is therefore a genuine function on the
center-reduced spectrum. By the proved neutral Wilson interpolation,
this phase function has an honest finite Wilson polynomial
representative with no forbidden charged monomials. The resulting
insertion is pointwise unit modulus and aligns every actual weight,
so its signed full index equals the real positive absolute orbital
sum exactly. Conversely every pointwise-bounded insertion is bounded
by that sum. This identifies the dual norm on the finite localized
neutral observable algebra, not any uniform coefficient/degree bound
or a claim for the uninserted index or fixed rank-independent Wilson
operator. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset MvPolynomial
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem actual_pointwise_bounded_insertion_absolute_bound
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(F:ActualTraceOrbit N k τ Y→ℂ)
    (U:∀o,‖F o‖≤1):
    ‖actualAllGenusInsertedIndex g n Bn ny B H F‖≤actualAllGenusAbsoluteSum g n Bn N k τ ny B H:=by
  let X:=ActualTraceOrbit N k τ Y
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  unfold actualAllGenusInsertedIndex actualAllGenusAbsoluteSum
  change ‖∑o:X,F o*w o‖≤∑o:X,‖w o‖
  calc
    _≤∑o:X,‖F o*w o‖:=norm_sum_le _ _
    _≤_:=sum_le_sum fun o _=>by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (U o)

theorem actual_neutral_wilson_attains_absolute_sum(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H):
    ∃P:ActualSignedTracePolynomial N,
      (∀d,P.coeff d≠0→(k:ℤ)∣signedWindingMonomialCharge d) ∧
      (∀o:ActualTraceOrbit N k τ Y,‖actualSignedTraceEvaluation P o‖=1) ∧
      actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H (actualSignedTraceEvaluation P)=
        (actualAllGenusAbsoluteSum g n Bn N k τ ny B H:ℂ):=by
  let X:=ActualTraceOrbit N k τ Y
  let Q:=ActualCenterReducedSpectrum N k τ Y
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let v:Q→ℂ:=actualCenterReducedWeight g n Bn ny B H
  let f:Q→ℂ:=fun q=>conj (v q)/(‖v q‖:ℂ)
  have E(o:X):v (actualCenterClass o)=w o:=rfl
  obtain ⟨P,G,F⟩:=actual_neutral_wilson_center_quotient_onto (N:=N) (k:=k) (τ:=τ) hk ny B f
  have W(o:X):w o≠0:=original_active_all_genus_orbital_weight_nonzero ny B HL g n Bn o
  have V(o:X):actualSignedTraceEvaluation P o=conj (w o)/(‖w o‖:ℂ):=by
    rw [F]
    unfold f
    rw [E]
  refine ⟨P,G,?_,?_⟩
  · intro o
    rw [V,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (W o))]
  · unfold actualAllGenusInsertedIndex actualAllGenusAbsoluteSum
    change (∑o:X,actualSignedTraceEvaluation P o*w o)=((∑o:X,‖w o‖:ℝ):ℂ)
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro o _
    rw [V,div_mul_eq_mul_div,mul_comm (conj (w o)),Complex.mul_conj']
    rw [pow_two,mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr (W o))]

theorem actual_neutral_wilson_dual_maximum(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H):
    IsGreatest
      {s:ℝ|∃P:ActualSignedTracePolynomial N,
        (∀d,P.coeff d≠0→(k:ℤ)∣signedWindingMonomialCharge d)∧
        (∀o:ActualTraceOrbit N k τ Y,‖actualSignedTraceEvaluation P o‖≤1)∧
        s=‖actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H (actualSignedTraceEvaluation P)‖}
      (actualAllGenusAbsoluteSum g n Bn N k τ ny B H):=by
  obtain ⟨P,G,U,E⟩:=actual_neutral_wilson_attains_absolute_sum (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B HL
  refine ⟨?_,?_⟩
  · refine ⟨P,G,fun o=>(U o).le,?_⟩
    rw [E,Complex.norm_real,Real.norm_of_nonneg]
    unfold actualAllGenusAbsoluteSum
    exact sum_nonneg fun _ _=>norm_nonneg _
  · rintro s ⟨Q,_,V,rfl⟩
    exact actual_pointwise_bounded_insertion_absolute_bound g n Bn ny B H _ V

#print axioms actual_neutral_wilson_attains_absolute_sum
#print axioms actual_neutral_wilson_dual_maximum
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
