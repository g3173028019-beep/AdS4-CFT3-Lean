import AdS4CFT3.TwistedABJMGenericPrincipalMonomialRigidity
/-! # Exact equality classes of physical chemical monomials
For generic balanced principal fugacities, two integer physical
chemical monomials have the same complex value iff their exponent
vectors differ by a constant vector. The forward implication
uses the verified monomial rigidity; the converse is simply
the balanced superpotential product raised to that integer.
This is a finite algebraic tool for deciding which residual
edges of an overlapping collision graph are actual divisors,
without any numerical phase comparison. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def physicalFlavorMonomial(Y:Flavors)(e:Fin 4→ℤ):ℂ:=∏a:Fin 4,Y a^e a

theorem physicalFlavorMonomial_nonzero {Y:Flavors}(ny:∀a,Y a≠0)(e:Fin 4→ℤ):
    physicalFlavorMonomial Y e≠0:=
  prod_ne_zero_iff.mpr (fun a _=>zpow_ne_zero _ (ny a))

theorem physicalFlavorMonomial_sub {Y:Flavors}(ny:∀a,Y a≠0)(e f:Fin 4→ℤ):
    physicalFlavorMonomial Y (e-f)=physicalFlavorMonomial Y e/physicalFlavorMonomial Y f:=by
  unfold physicalFlavorMonomial
  rw [←prod_div_distrib]
  apply prod_congr rfl
  intro a _
  exact zpow_sub₀ (ny a) _ _

theorem physicalFlavorMonomial_const {Y:Flavors}(B:balanced Y)(m:ℤ):
    physicalFlavorMonomial Y (fun _=>m)=1:=by
  unfold physicalFlavorMonomial
  change (∏a:Fin 4,Y a^m)=1
  rw [prod_zpow,B,one_zpow]

theorem generic_flavor_monomial_equality_iff {Y:Flavors}(ny:∀a,Y a≠0)
    (B:balanced Y)(M:BalancedMonomialOnly Y)(e f:Fin 4→ℤ):
    physicalFlavorMonomial Y e=physicalFlavorMonomial Y f↔
      ∃m:ℤ,∀a,e a-f a=m:=by
  constructor
  · intro E
    have P:physicalFlavorMonomial Y (e-f)=1:=by
      rw [physicalFlavorMonomial_sub ny,E,div_self (physicalFlavorMonomial_nonzero ny _)]
    exact ⟨e 3-f 3,M (e-f) P⟩
  · rintro ⟨m,H⟩
    have D:e-f=(fun _=>m):=funext H
    have P:physicalFlavorMonomial Y e/physicalFlavorMonomial Y f=1:=by
      rw [←physicalFlavorMonomial_sub ny,D,physicalFlavorMonomial_const B]
    exact (div_eq_one_iff_eq (physicalFlavorMonomial_nonzero ny _)).mp P

#print axioms generic_flavor_monomial_equality_iff
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
