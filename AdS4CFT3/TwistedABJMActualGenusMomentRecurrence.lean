import AdS4CFT3.TwistedABJMActualLocalizedFrobeniusStructure
/-! # Exact finite-spectrum genus recurrence with fixed independent flux coordinates

The finite actual active Bethe spectrum has genuine
reference-handle eigenvalues K_c. Their characteristic
polynomial P(X)=Π_c(X−K_c) annihilates each eigenvalue,
including degeneracies (distinct eigenvalues need not
be assumed). For any fixed primitive magnetic vector,
the complete signed physical genus sequence satisfies
the polynomial recurrence with coefficients of P.

This is the finite-rank semisimple TQFT moment/handle
recursion, not a bound on the genus-fixed large-N index.
The flux of flavor zero is adjusted exactly with genus
to preserve the original twist constraint. Negative
integer powers are safe because all active K_c are
nonzero. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def physicalTwistFromIndependentCoordinates(g:ℕ)(μ:Fin 3→ℤ):Fin 4→ℤ:=
  ![2*(1-(g:ℤ))-∑i:Fin 3,μ i,μ 0,μ 1,μ 2]

theorem physical_twist_from_coordinates_balanced(g:ℕ)(μ:Fin 3→ℤ):
    ∑a:Fin 4,physicalTwistFromIndependentCoordinates g μ a=2*(1-(g:ℤ)):=by
  simp [physicalTwistFromIndependentCoordinates,Fin.sum_univ_four,Fin.sum_univ_three] <;> ring

def actualHandleCharacteristicPolynomial(N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):ℂ[X]:=
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  ∏c:ActiveQuotientPoint N k τ Y,(X-C (quotientReferenceHandle ny B H c))

theorem actual_handle_characteristic_eval_zero(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (c:ActiveQuotientPoint N k τ Y):
    (actualHandleCharacteristicPolynomial N k τ ny B H).eval (quotientReferenceHandle ny B H c)=0:=by
  unfold actualHandleCharacteristicPolynomial
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  rw [eval_prod]
  apply prod_eq_zero (mem_univ c)
  simp

theorem actual_handle_characteristic_monic(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):
    (actualHandleCharacteristicPolynomial N k τ ny B H).Monic:=by
  unfold actualHandleCharacteristicPolynomial
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  exact monic_prod_of_monic _ _ (fun c _=>monic_X_sub_C (quotientReferenceHandle ny B H c))

theorem actual_handle_characteristic_degree(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):
    (actualHandleCharacteristicPolynomial N k τ ny B H).natDegree=Nat.card (ActiveQuotientPoint N k τ Y):=by
  unfold actualHandleCharacteristicPolynomial
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  change (characteristic (fun c:ActiveQuotientPoint N k τ Y=>quotientReferenceHandle ny B H c)).natDegree=_
  rw [characteristic_natDegree,Nat.card_eq_fintype_card]

theorem actual_handle_characteristic_constant_nonzero(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H):
    (actualHandleCharacteristicPolynomial N k τ ny B H).coeff 0≠0:=by
  rw [coeff_zero_eq_eval_zero]
  unfold actualHandleCharacteristicPolynomial
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  rw [eval_prod]
  apply prod_ne_zero_iff.mpr
  intro c _
  simp only [eval_sub,eval_X,eval_C,zero_sub,neg_ne_zero]
  exact quotient_reference_handle_nonzero ny B L c

def actualFluxCharacteristic(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(μ:Fin 3→ℤ)
    (c:ActiveQuotientPoint N k τ Y):ℂ:=
  ∏i:Fin 3,(quotientMagneticCharacter ny B H i c)^(μ i)

def actualHandleMoment(N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(μ:Fin 3→ℤ)(t:ℤ):ℂ:=
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  ∑c:ActiveQuotientPoint N k τ Y,(quotientReferenceHandle ny B H c)^t*actualFluxCharacteristic ny B H μ c

theorem actual_handle_moments_recurrence(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (μ:Fin 3→ℤ)(t:ℤ):
    ∑j∈(actualHandleCharacteristicPolynomial N k τ ny B H).support,
      (actualHandleCharacteristicPolynomial N k τ ny B H).coeff j*
        actualHandleMoment N k τ ny B H μ (t+(j:ℤ))=0:=by
  let p:=actualHandleCharacteristicPolynomial N k τ ny B H
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  change (∑j∈p.support,p.coeff j*actualHandleMoment N k τ ny B H μ (t+(j:ℤ)))=0
  simp only [actualHandleMoment,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro c _
  have E:(∑j∈p.support,p.coeff j*
      ((quotientReferenceHandle ny B H c)^(t+(j:ℤ))*actualFluxCharacteristic ny B H μ c))=
      (quotientReferenceHandle ny B H c)^t*actualFluxCharacteristic ny B H μ c*
        p.eval (quotientReferenceHandle ny B H c):=by
    rw [eval_eq_sum,Polynomial.sum,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [zpow_add₀ (quotient_reference_handle_nonzero ny B L c),zpow_natCast]
    ring
  have V:p.eval (quotientReferenceHandle ny B H c)=0:=actual_handle_characteristic_eval_zero ny B H c
  rw [E,V]
  exact mul_zero _

theorem actual_original_index_is_handle_moment(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (g:ℕ)(μ:Fin 3→ℤ):
    originalActiveAllGenusIndex g (physicalTwistFromIndependentCoordinates g μ)
      (physical_twist_from_coordinates_balanced g μ) N k τ ny B H=
      actualHandleMoment N k τ ny B H μ ((g:ℤ)-1):=by
  rw [original_active_all_genus_sum_is_quotient]
  unfold quotientActiveAllGenusIndex actualHandleMoment
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  apply sum_congr rfl
  intro c _
  rw [actual_quotient_flux_genus_factorization ny B L g _ (physical_twist_from_coordinates_balanced g μ)]
  simp [actualFluxCharacteristic,physicalTwistFromIndependentCoordinates,Fin.prod_univ_three] <;> ring

theorem actual_original_genus_index_recurrence(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (μ:Fin 3→ℤ)(g:ℕ):
    ∑j∈(actualHandleCharacteristicPolynomial N k τ ny B H).support,
      (actualHandleCharacteristicPolynomial N k τ ny B H).coeff j*
        originalActiveAllGenusIndex (g+j) (physicalTwistFromIndependentCoordinates (g+j) μ)
          (physical_twist_from_coordinates_balanced (g+j) μ) N k τ ny B H=0:=by
  have E(j:ℕ):(((g+j:ℕ):ℤ)-1)=((g:ℤ)-1)+(j:ℤ):=by push_cast;omega
  simp_rw [actual_original_index_is_handle_moment ny B L,E]
  exact actual_handle_moments_recurrence ny B L μ ((g:ℤ)-1)

#print axioms actual_handle_moments_recurrence
#print axioms actual_original_genus_index_recurrence
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
