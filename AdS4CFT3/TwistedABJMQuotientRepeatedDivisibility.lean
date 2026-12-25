import AdS4CFT3.TwistedABJMSymmetricQuotientChart
import AdS4CFT3.TwistedABJMCharacteristicMultiplicity
/-! # Repeated-root multiplicities of exact symmetric quotient zeros
The quotient rows encode full monic divisibility at every zero,
including at repeated roots; this does not require that the point
is itself an original distinct-root vacuum or is obtained by a
limit of such vacua. The original cleared scalar row polynomial
at a collided gauge eigenvalue therefore has vanishing first jet.
This is stronger than the individual original rational row
equations, which count a repeated root only once. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Finset
variable {N:ℕ}

theorem quotient_zero_full_original_divisibility {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint N)
    (Q:quotientRows k τ Y (coefficientMap z)=0):
    characteristic (lowerTuple z)∣lowerRowPolynomial k Y (upperTuple z)∧
    characteristic (upperTuple z)∣upperRowPolynomial k τ Y (lowerTuple z):=by
  have L:=modByMonic_coefficient_reconstruction
    (symmetricLowerR k Y (fun a=>(Y a)⁻¹) (monicCoefficientPoly (upperTuple (coefficientMap z))))
    (lowerTuple (coefficientMap z))
  have U:=modByMonic_coefficient_reconstruction
    (symmetricUpperR k τ Y (fun a=>(Y a)⁻¹) (monicCoefficientPoly (lowerTuple (coefficientMap z))))
    (upperTuple (coefficientMap z))
  change coefficientPoly (lowerTuple (quotientRows k τ Y (coefficientMap z)))=
    quotientLowerR k Y (fun a=>(Y a)⁻¹) (coefficientMap z) at L
  change coefficientPoly (upperTuple (quotientRows k τ Y (coefficientMap z)))=
    quotientUpperR k τ Y (fun a=>(Y a)⁻¹) (coefficientMap z) at U
  rw [Q,quotientLower_coefficientMap] at L
  rw [Q,quotientUpper_coefficientMap] at U
  have L0:coefficientPoly (lowerTuple (0:CoeffPoint N))=0:=by
    simp [coefficientPoly,lowerTuple]
  have U0:coefficientPoly (upperTuple (0:CoeffPoint N))=0:=by
    simp [coefficientPoly,upperTuple]
  rw [L0] at L
  rw [U0] at U
  have LL:characteristic (lowerTuple z)∣symmetricLower k N Y (characteristic (upperTuple z)):=
    (modByMonic_eq_zero_iff_dvd (characteristic_monic _)).mp L.symm
  have UU:characteristic (upperTuple z)∣symmetricUpper k N τ Y (characteristic (lowerTuple z)):=
    (modByMonic_eq_zero_iff_dvd (characteristic_monic _)).mp U.symm
  constructor
  · rw [genuine_lower_characteristic_row k ny B,Fintype.card_fin]
    exact LL
  · rw [genuine_upper_characteristic_row k τ ny,Fintype.card_fin]
    exact dvd_mul_of_dvd_right UU _

theorem quotient_zero_repeated_root_derivatives {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint N)
    (Q:quotientRows k τ Y (coefficientMap z)=0):
    (∀i j:Fin N,i≠j→lowerTuple z i=lowerTuple z j→
      (lowerRowPolynomial k Y (upperTuple z)).derivative.eval (lowerTuple z i)=0)∧
    (∀i j:Fin N,i≠j→upperTuple z i=upperTuple z j→
      (upperRowPolynomial k τ Y (lowerTuple z)).derivative.eval (upperTuple z i)=0):=by
  obtain ⟨L,U⟩:=quotient_zero_full_original_divisibility ny B z Q
  exact ⟨fun i j h e=>(double_root_derivative_zero (two_distinct_labels_force_square_dvd _ h e L)).2,
    fun i j h e=>(double_root_derivative_zero (two_distinct_labels_force_square_dvd _ h e U)).2⟩

#print axioms quotient_zero_repeated_root_derivatives
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
