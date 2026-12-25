import AdS4CFT3.TwistedABJMFluxLatticeGenusFactorization
/-! # Physical semisimple sewing for all genera and the actual integral twist lattice

For the true finite active quotient spectrum, multiplication
of observables is pointwise, sphere trace weights are
the inverse of the actual reference handle K, and each
primitive background flux insertion is multiplication
by the genuine χ_a. Gluing two punctured pieces uses the
inverse diagonal sphere metric K, not a conventionally
chosen absolute value. Closing a nonseparating handle
increments genus and adds the reference flux -2e₀.

All identities use the exact complex orbital terms, so
cancellation of the uninserted sum does not spoil the
diagonal Frobenius form. The algebra is localized on the
regular active Bethe solutions; it does not assert that
all singular vacua have been included or that the full
large-rank complex sum is dominated by one orbit. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def referenceSphereTwist:Fin 4→ℤ:=![2,0,0,0]

theorem reference_sphere_twist_balanced:
    ∑a:Fin 4,referenceSphereTwist a=2*(1-(0:ℤ)):=by
  simp [referenceSphereTwist,Fin.sum_univ_four]

theorem genus_increase_twist_balanced {g:ℕ}{n:Fin 4→ℤ}
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    ∑a:Fin 4,(n+referenceGenusTwoTwist) a=2*(1-((g+1:ℕ):ℤ)):=by
  simp only [Pi.add_apply,sum_add_distrib,Bn,reference_genus_two_twist_balanced]
  push_cast
  ring

theorem sewing_twist_balanced {g h:ℕ}{n m:Fin 4→ℤ}
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(Bm:∑a:Fin 4,m a=2*(1-(h:ℤ))):
    ∑a:Fin 4,(n+m+referenceGenusTwoTwist) a=2*(1-((g+h:ℕ):ℤ)):=by
  simp only [Pi.add_apply,sum_add_distrib,Bn,Bm,reference_genus_two_twist_balanced]
  push_cast
  ring

theorem primitive_insertion_twist_balanced {g:ℕ}{n:Fin 4→ℤ}
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(i:Fin 3):
    ∑a:Fin 4,(n+primitiveMagneticTwist i) a=2*(1-(g:ℤ)):=by
  rw [show ∑a:Fin 4,(n+primitiveMagneticTwist i) a=(∑a:Fin 4,n a)+(∑a:Fin 4,primitiveMagneticTwist i a) from sum_add_distrib]
  rw [Bn,primitive_magnetic_twist_balanced]
  ring

theorem actual_sphere_orbital_metric(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (c:ActiveQuotientPoint N k τ Y):
    quotientOrbitalWeight 0 referenceSphereTwist ny B H c=(quotientReferenceHandle ny B H c)⁻¹:=by
  rw [actual_quotient_flux_genus_factorization ny B L 0 referenceSphereTwist reference_sphere_twist_balanced]
  simp [referenceSphereTwist]

theorem actual_nonseparating_handle_sewing(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(c:ActiveQuotientPoint N k τ Y):
    quotientOrbitalWeight (g+1) (n+referenceGenusTwoTwist) ny B H c=
      quotientReferenceHandle ny B H c*quotientOrbitalWeight g n ny B H c:=by
  rw [actual_quotient_flux_genus_factorization ny B L (g+1) _ (genus_increase_twist_balanced Bn),
    actual_quotient_flux_genus_factorization ny B L g n Bn]
  simp only [Nat.cast_add,Nat.cast_one,Pi.add_apply]
  have E:((g:ℤ)+1)-1=((g:ℤ)-1)+1:=by omega
  rw [E,zpow_add₀ (quotient_reference_handle_nonzero ny B L c),zpow_one]
  simp [referenceGenusTwoTwist]
  ring

theorem actual_separating_orbital_sewing(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (g h:ℕ)(n m:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(Bm:∑a:Fin 4,m a=2*(1-(h:ℤ)))
    (c:ActiveQuotientPoint N k τ Y):
    quotientOrbitalWeight (g+h) (n+m+referenceGenusTwoTwist) ny B H c=
      quotientReferenceHandle ny B H c*quotientOrbitalWeight g n ny B H c*quotientOrbitalWeight h m ny B H c:=by
  rw [actual_quotient_flux_genus_factorization ny B L (g+h) _ (sewing_twist_balanced Bn Bm),
    actual_quotient_flux_genus_factorization ny B L g n Bn,
    actual_quotient_flux_genus_factorization ny B L h m Bm]
  have E:((g+h:ℕ):ℤ)-1=1+((g:ℤ)-1)+((h:ℤ)-1):=by push_cast;omega
  rw [E,zpow_add₀ (quotient_reference_handle_nonzero ny B L c),
    zpow_add₀ (quotient_reference_handle_nonzero ny B L c),zpow_one]
  simp [referenceGenusTwoTwist,Pi.add_apply,zpow_add₀ (quotient_magnetic_character_nonzero ny B L 0 c),
    zpow_add₀ (quotient_magnetic_character_nonzero ny B L 1 c),zpow_add₀ (quotient_magnetic_character_nonzero ny B L 2 c)]
  ring

theorem actual_primitive_magnetic_insertion(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(i:Fin 3)(c:ActiveQuotientPoint N k τ Y):
    quotientOrbitalWeight g (n+primitiveMagneticTwist i) ny B H c=
      quotientMagneticCharacter ny B H i c*quotientOrbitalWeight g n ny B H c:=by
  rw [actual_quotient_flux_genus_factorization ny B L g _ (primitive_insertion_twist_balanced Bn i),
    actual_quotient_flux_genus_factorization ny B L g n Bn]
  fin_cases i <;> simp [primitiveMagneticTwist,Pi.add_apply,
    zpow_add₀ (quotient_magnetic_character_nonzero ny B L _ c)] <;> ring

#print axioms actual_sphere_orbital_metric
#print axioms actual_separating_orbital_sewing
#print axioms actual_primitive_magnetic_insertion
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
