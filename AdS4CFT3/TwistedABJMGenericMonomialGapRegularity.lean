import AdS4CFT3.TwistedABJMGenericMonomialDivisorTest
/-! # A two-unit exponent gap excludes every true matter divisor
All four physical oriented divisor exponent vectors have
coordinate differences in [−1,1]. Since generic balanced
chemical monomial equality changes all coordinates by the
same constant, a monomial with any two exponents differing
by at least two cannot be a genuine numerator or denominator
singularity. This simple finite criterion is suited to the
otherwise unaccounted edges of overlapping-square graphs. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape

theorem actualDivisorExponent_gap_le(a i j:Fin 4):
    |actualDivisorExponent a i-actualDivisorExponent a j|≤1:=by
  unfold actualDivisorExponent
  split_ifs <;>norm_num <;>omega

theorem physical_monomial_matter_regular_of_gap {Y:Flavors}(ny:∀a,Y a≠0)
    (B:balanced Y)(M:BalancedMonomialOnly Y)(e:Fin 4→ℤ)
    (i j:Fin 4)(G:2≤|e i-e j|):
    regular Y (physicalFlavorMonomial Y e):=by
  apply (generic_monomial_matter_regular_iff ny B M e).mpr
  intro a
  rintro ⟨m,H⟩
  have E:e i-e j=actualDivisorExponent a i-actualDivisorExponent a j:=by
    linarith [H i,H j]
  rw [E] at G
  have C:=actualDivisorExponent_gap_le a i j
  omega

theorem overlapping_square_cross_monomials_regular {Y:Flavors}(ny:∀a,Y a≠0)
    (B:balanced Y)(M:BalancedMonomialOnly Y):
    regular Y (physicalFlavorMonomial Y ![2,0,1,0])∧
    regular Y (physicalFlavorMonomial Y ![0,2,1,0])∧
    regular Y (physicalFlavorMonomial Y ![-1,0,-2,0])∧
    regular Y (physicalFlavorMonomial Y ![0,1,1,-1]):=
  ⟨physical_monomial_matter_regular_of_gap ny B M _ 0 1 (by decide),
    physical_monomial_matter_regular_of_gap ny B M _ 1 0 (by decide),
    physical_monomial_matter_regular_of_gap ny B M _ 1 2 (by decide),
    physical_monomial_matter_regular_of_gap ny B M _ 1 3 (by decide)⟩

#print axioms overlapping_square_cross_monomials_regular
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
