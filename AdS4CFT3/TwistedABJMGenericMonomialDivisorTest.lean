import AdS4CFT3.TwistedABJMGenericFlavorMonomialEquality
/-! # Exact exponent-vector test for matter divisors
Under nonzero generic balanced chemical fugacities, a chemical
monomial is singular exactly when its exponent vector equals
one of the four true divisor exponent vectors modulo addition
of a constant vector: +unit label for the two denominator
divisors, −unit label for the two numerator divisors.
This allows exact finite graph-incidence checks for overlapping
chiral collisions using integer exponent vectors alone. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def actualDivisorExponent(a:Fin 4):Fin 4→ℤ:=
  fun b=>if b=a then (if a.val<2 then 1 else -1) else 0

theorem actualDivisorMonomial(Y:Flavors)(a:Fin 4):
    physicalFlavorMonomial Y (actualDivisorExponent a)=poleFactor Y a:=by
  unfold physicalFlavorMonomial
  rw [prod_eq_single a]
  · simp [actualDivisorExponent,poleFactor]
  · intro b hb ne
    simp [actualDivisorExponent,ne]
  · simp

theorem regular_iff_avoid_true_divisors {Y:Flavors}(ny:∀a,Y a≠0)(r:ℂ):
    regular Y r↔∀a:Fin 4,r≠poleFactor Y a:=by
  constructor
  · intro R a E
    fin_cases a
    · have H:r=Y 0:=E
      apply R.2
      simp [denominator,H]
    · have H:r=Y 1:=E
      apply R.2
      simp [denominator,H]
    · have H:r=(Y 2)⁻¹:=E
      apply R.1
      simp [numerator,H,ny 2,mul_inv_cancel₀]
    · have H:r=(Y 3)⁻¹:=E
      apply R.1
      simp [numerator,H,ny 3,mul_inv_cancel₀]
  · intro H
    constructor
    · unfold numerator
      apply mul_ne_zero
      · intro E
        have T:r=(Y 2)⁻¹:=by
          apply mul_left_cancel₀ (ny 2)
          rw [←sub_eq_zero.mp E,mul_inv_cancel₀ (ny 2)]
        exact H 2 T
      · intro E
        have T:r=(Y 3)⁻¹:=by
          apply mul_left_cancel₀ (ny 3)
          rw [←sub_eq_zero.mp E,mul_inv_cancel₀ (ny 3)]
        exact H 3 T
    · unfold denominator
      exact mul_ne_zero (fun E=>H 0 (sub_eq_zero.mp E).symm)
        (fun E=>H 1 (sub_eq_zero.mp E).symm)

theorem generic_monomial_matter_regular_iff {Y:Flavors}(ny:∀a,Y a≠0)
    (B:balanced Y)(M:BalancedMonomialOnly Y)(e:Fin 4→ℤ):
    regular Y (physicalFlavorMonomial Y e)↔
      ∀a:Fin 4,¬∃m:ℤ,∀b,e b-actualDivisorExponent a b=m:=by
  rw [regular_iff_avoid_true_divisors ny]
  apply forall_congr'
  intro a
  rw [←actualDivisorMonomial Y a]
  exact not_congr (generic_flavor_monomial_equality_iff ny B M e (actualDivisorExponent a))

#print axioms generic_monomial_matter_regular_iff
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
