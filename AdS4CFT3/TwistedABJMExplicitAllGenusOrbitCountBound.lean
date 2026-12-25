import AdS4CFT3.TwistedABJMWeightedQuotientPolynomialDegree
/-! # Explicit polynomial growth bound for the entire actual active orbit count

Fix arbitrary chemical and topological coefficients. The
monic degree-N characteristic polynomials in the symmetric
coefficient variables have mixed degree budget N.
The genuine quotient-row numerators have budget k+2N:
linear rescaling of X by a constant chemical coefficient
preserves the mixed budget, and the two matter factors
and Chern-Simons power contribute respectively 2N and k.
Division by a monic characteristic cannot increase it.

Consequently every one of the original 2N quotient row
polynomials has totalDegree ≤ k+2N. The exact finite
active-spectrum persistence/interpolation count already
proved in coefficient variables now gives the explicit
uniform bound
    V_N ≤ (2N(k+2N)+1)^(2N).
No regularity of the discarded algebraic zeros is
assumed. This controls the active-orbit entropy of the
actual all-genus weight formalization, not just one
selected saddle or the previous specialized genus-three
namespace. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Finset MvPolynomial
variable {N:ℕ}{σ:Type*}

theorem mixed_budget_monic_coefficient_poly(a:Fin N→MvPolynomial σ ℂ)
    (A:∀i,(a i).totalDegree≤1):
    MixedCoeffDegreeBudget N (monicCoefficientPoly a):=by
  unfold monicCoefficientPoly coefficientPoly
  apply mixed_budget_add
  · simpa only [one_mul] using mixed_budget_pow (mixed_budget_X (σ:=σ)) N
  · apply mixed_budget_finset_sum
    intro i _
    apply mixed_budget_mono (mixed_budget_monomial i.val (a i))
    have h:=A i
    have I:=i.isLt
    omega

theorem actual_lower_characteristic_mixed_budget:
    MixedCoeffDegreeBudget N
      (monicCoefficientPoly (lowerTuple (MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ))):=by
  apply mixed_budget_monic_coefficient_poly
  intro i
  simp [lowerTuple]

theorem actual_upper_characteristic_mixed_budget:
    MixedCoeffDegreeBudget N
      (monicCoefficientPoly (upperTuple (MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ))):=by
  apply mixed_budget_monic_coefficient_poly
  intro i
  simp [upperTuple]

theorem actual_lower_row_mixed_degree(k:ℕ)(Y:Flavors):
    MixedCoeffDegreeBudget (k+N+N)
      (quotientLowerR k (fun a=>MvPolynomial.C (Y a)) (fun a=>MvPolynomial.C ((Y a)⁻¹))
        (MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ)):=by
  let c:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ:=MvPolynomial.X
  let P:=monicCoefficientPoly (lowerTuple c)
  let Q:=monicCoefficientPoly (upperTuple c)
  have MP:P.Monic:=monicCoefficientPoly_monic _
  have NP:P.natDegree=N:=monicCoefficientPoly_natDegree _
  have BP:MixedCoeffDegreeBudget P.natDegree P:=by rw [NP];exact actual_lower_characteristic_mixed_budget
  have BQ:MixedCoeffDegreeBudget N Q:=actual_upper_characteristic_mixed_budget
  have F(a:ℂ):MixedCoeffDegreeBudget N (Q.comp (Polynomial.C (MvPolynomial.C a)*Polynomial.X)):=
    mixed_budget_comp_linear BQ _ (totalDegree_C a)
  have K:MixedCoeffDegreeBudget k (Polynomial.X^k:Polynomial (MvPolynomial (CoeffIndex N) ℂ)):=by
    simpa only [one_mul] using mixed_budget_pow mixed_budget_X k
  change MixedCoeffDegreeBudget (k+N+N) ((symmetricLowerR k (fun a=>MvPolynomial.C (Y a)) (fun a=>MvPolynomial.C ((Y a)⁻¹)) Q)%ₘP)
  apply mixed_budget_monic_remainder MP BP
  unfold symmetricLowerR
  apply mixed_budget_sub
  · exact mixed_budget_mul (mixed_budget_mul K (F (Y 2)⁻¹)) (F (Y 3)⁻¹)
  · exact mixed_budget_mono (mixed_budget_mul (F (Y 0)) (F (Y 1))) (by omega)

theorem actual_upper_row_mixed_degree(k:ℕ)(τ:ℂ)(Y:Flavors):
    MixedCoeffDegreeBudget (k+N+N)
      (quotientUpperR k (MvPolynomial.C τ) (fun a=>MvPolynomial.C (Y a)) (fun a=>MvPolynomial.C ((Y a)⁻¹))
        (MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ)):=by
  let c:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ:=MvPolynomial.X
  let P:=monicCoefficientPoly (lowerTuple c)
  let Q:=monicCoefficientPoly (upperTuple c)
  have MQ:Q.Monic:=monicCoefficientPoly_monic _
  have NQ:Q.natDegree=N:=monicCoefficientPoly_natDegree _
  have BQ:MixedCoeffDegreeBudget Q.natDegree Q:=by rw [NQ];exact actual_upper_characteristic_mixed_budget
  have BP:MixedCoeffDegreeBudget N P:=actual_lower_characteristic_mixed_budget
  have F(a:ℂ):MixedCoeffDegreeBudget N (P.comp (Polynomial.C (MvPolynomial.C a)*Polynomial.X)):=
    mixed_budget_comp_linear BP _ (totalDegree_C a)
  have K:MixedCoeffDegreeBudget k (Polynomial.X^k:Polynomial (MvPolynomial (CoeffIndex N) ℂ)):=by
    simpa only [one_mul] using mixed_budget_pow mixed_budget_X k
  have J:MixedCoeffDegreeBudget 0 (Polynomial.C (MvPolynomial.C τ):Polynomial (MvPolynomial (CoeffIndex N) ℂ)):=by
    simpa only [totalDegree_C] using mixed_budget_C (MvPolynomial.C τ)
  change MixedCoeffDegreeBudget (k+N+N) ((symmetricUpperR k (MvPolynomial.C τ) (fun a=>MvPolynomial.C (Y a)) (fun a=>MvPolynomial.C ((Y a)⁻¹)) P)%ₘQ)
  apply mixed_budget_monic_remainder MQ BQ
  unfold symmetricUpperR
  apply mixed_budget_sub
  · simpa only [zero_add] using mixed_budget_mul (mixed_budget_mul (mixed_budget_mul J K) (F (Y 2))) (F (Y 3))
  · exact mixed_budget_mono (mixed_budget_mul (F (Y 0)⁻¹) (F (Y 1)⁻¹)) (by omega)

theorem actual_quotient_row_explicit_totalDegree(k:ℕ)(τ:ℂ)(Y:Flavors)(u:CoeffIndex N):
    (quotientRowPolynomial k τ Y u).totalDegree≤k+2*N:=by
  cases u with
  | inl i =>
    change ((quotientLowerR k (fun a=>MvPolynomial.C (Y a)) (fun a=>MvPolynomial.C ((Y a)⁻¹))
      (MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ)).coeff i.val).totalDegree≤k+2*N
    have H:=mixed_budget_coeff_degree (actual_lower_row_mixed_degree (N:=N) k Y) i.val
    omega
  | inr j =>
    change ((quotientUpperR k (MvPolynomial.C τ) (fun a=>MvPolynomial.C (Y a)) (fun a=>MvPolynomial.C ((Y a)⁻¹))
      (MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ)).coeff j.val).totalDegree≤k+2*N
    have H:=mixed_budget_coeff_degree (actual_upper_row_mixed_degree (N:=N) k τ Y) j.val
    omega

def actualQuotientDegreeBudget(N k:ℕ):ℕ:=2*N*(k+2*N)+1

theorem actual_quotient_degree_box_explicit(N k:ℕ)(τ:ℂ)(Y:Flavors):
    quotientDegreeBox N k τ Y≤actualQuotientDegreeBudget N k:=by
  unfold quotientDegreeBox actualQuotientDegreeBudget
  apply Nat.add_le_add_right
  calc
    (∑u:CoeffIndex N,(quotientRowPolynomial k τ Y u).totalDegree)≤
      ∑_u:CoeffIndex N,(k+2*N):=sum_le_sum (fun u _=>actual_quotient_row_explicit_totalDegree k τ Y u)
    _=2*N*(k+2*N):=by simp [Fintype.card_sum,two_mul]

theorem actual_active_quotient_explicit_cardinality(N k:ℕ)(τ:ℂ)(Y:Flavors)
    [Fintype (ActiveQuotientPoint N k τ Y)]:
    Fintype.card (ActiveQuotientPoint N k τ Y)≤(actualQuotientDegreeBudget N k)^(2*N):=by
  have H:=finite_active_coefficient_list_bound
    (fun x:ActiveQuotientPoint N k τ Y=>x.val) Subtype.val_injective
    (fun x=>x.property.1.2) (fun x=>x.property.2)
  exact H.trans (Nat.pow_le_pow_left (actual_quotient_degree_box_explicit N k τ Y) _)

theorem actual_active_orbit_explicit_cardinality(N k:ℕ)(τ:ℂ){Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)[Fintype (Quotient (activeWeylSetoid N k τ Y))]:
    Fintype.card (Quotient (activeWeylSetoid N k τ Y))≤(actualQuotientDegreeBudget N k)^(2*N):=by
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  rw [Fintype.card_congr (actualActiveWeylQuotientEquiv ny B)]
  exact actual_active_quotient_explicit_cardinality N k τ Y

#print axioms actual_quotient_row_explicit_totalDegree
#print axioms actual_active_orbit_explicit_cardinality
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
