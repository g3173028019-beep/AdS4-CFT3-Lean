import AdS4CFT3.TwistedABJMQuotientRepeatedDivisibility
import AdS4CFT3.TwistedABJMPureWeylCollisionExclusion
/-! # All higher repeated-root derivative conditions of the actual quotient
The full characteristic divisibility at a true symmetric
quotient zero implies that every derivative below the label
multiplicity vanishes in the exact cleared row polynomial.
For rank three, a triple Weyl root at either gauge node thus
requires the actual second derivative equation, in addition
to the first derivative/log-slope equation. The established
positive-level opposite-score obstruction excludes both nodes
being entirely repeated. These are necessary algebraic tests
for a nonzero-determinant pure-Weyl boundary and do not assume
that such a boundary cannot occur. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Finset

theorem characteristic_divisibility_all_derivative_orders {N:ℕ}(x:Fin N→ℂ)
    {p:ℂ[X]}(D:characteristic x∣p){a:ℂ}{m:ℕ}(H:m<fiberMultiplicity x a):
    (derivative^[m] p).eval a=0:=by
  have E:=characteristic_dvd_preserves_fiber_multiplicity x a D
  have V: (X-C a)^(fiberMultiplicity x a-m)∣derivative^[m] p:=
    pow_sub_dvd_iterate_derivative_of_pow_dvd m E
  have W0:X-C a∣(X-C a)^(fiberMultiplicity x a-m):=by
    simpa only [pow_one] using (pow_dvd_pow (X-C a) (show 1≤fiberMultiplicity x a-m by omega))
  have W:X-C a∣(derivative^[m] p):=W0.trans V
  exact dvd_iff_isRoot.mp W

theorem quotient_zero_all_repeated_derivative_orders {N k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint N)
    (Q:quotientRows k τ Y (coefficientMap z)=0):
    (∀a m,m<fiberMultiplicity (lowerTuple z) a→
      (derivative^[m] (lowerRowPolynomial k Y (upperTuple z))).eval a=0)∧
      (∀a m,m<fiberMultiplicity (upperTuple z) a→
      (derivative^[m] (upperRowPolynomial k τ Y (lowerTuple z))).eval a=0):=by
  obtain ⟨L,U⟩:=quotient_zero_full_original_divisibility ny B z Q
  exact ⟨fun a m h=>characteristic_divisibility_all_derivative_orders _ L h,
    fun a m h=>characteristic_divisibility_all_derivative_orders _ U h⟩

theorem rank_three_total_lower_multiplicity {ξ:Fin 3→ℂ}{a:ℂ}(H:∀i,ξ i=a):
    fiberMultiplicity ξ a=3:=by simp [fiberMultiplicity,H]
theorem rank_three_total_upper_multiplicity {η:Fin 3→ℂ}{a:ℂ}(H:∀j,η j=a):
    fiberMultiplicity η a=3:=rank_three_total_lower_multiplicity H

theorem rank_three_quotient_triple_lower_second_derivative {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint 3)
    (Q:quotientRows k τ Y (coefficientMap z)=0){a:ℂ}(H:∀i,lowerTuple z i=a):
    ((lowerRowPolynomial k Y (upperTuple z)).derivative.derivative).eval a=0:=by
  have C:=rank_three_total_lower_multiplicity H
  have E:2<fiberMultiplicity (lowerTuple z) a:=by rw [C];decide
  exact (quotient_zero_all_repeated_derivative_orders ny B z Q).1 a 2 E

theorem rank_three_quotient_triple_upper_second_derivative {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint 3)
    (Q:quotientRows k τ Y (coefficientMap z)=0){a:ℂ}(H:∀i,upperTuple z i=a):
    ((upperRowPolynomial k τ Y (lowerTuple z)).derivative.derivative).eval a=0:=by
  have C:=rank_three_total_upper_multiplicity H
  have E:2<fiberMultiplicity (upperTuple z) a:=by rw [C];decide
  exact (quotient_zero_all_repeated_derivative_orders ny B z Q).2 a 2 E

#print axioms quotient_zero_all_repeated_derivative_orders
#print axioms rank_three_quotient_triple_lower_second_derivative
#print axioms rank_three_quotient_triple_upper_second_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
