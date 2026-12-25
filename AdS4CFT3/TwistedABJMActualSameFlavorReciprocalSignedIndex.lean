import AdS4CFT3.TwistedABJMActualSameFlavorReciprocalSpectrum
import AdS4CFT3.TwistedABJMActualUniversalOddGenusMoments
/-! Exact COMPLETE original universal genus-three signed-index
covariance under the same-flavor reciprocal node swap. The actual
full Weyl spectrum is bijected and every actual orbital weight is
unchanged. In the special matching topological fixed locus this
symmetry never makes an orbit's conjugate-negative partner: it is
strictly sign-preserving, and generic τ=1 is not even fixed. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{Y H:Flavors}{τ c:ℂ}

theorem actual_same_flavor_reciprocal_universal_eigenvalue (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (nc:c≠0)(nt:τ≠0)(C:c^k=τ)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualUniversalHandleEigenvalue ny B H (actualSameFlavorReciprocalOrbitEquiv ny B nc nt C o)=
      actualUniversalHandleEigenvalue ny B H o:=by
  refine Quotient.inductionOn o ?_
  intro z
  change actualUniversalHandleEigenvalue ny B H (Quotient.mk _ (actualSameFlavorReciprocalActiveRoot ny B nc nt C z))=
    actualUniversalHandleEigenvalue ny B H (Quotient.mk _ z)
  rw [actual_universal_handle_eigenvalue_original ny B L,actual_universal_handle_eigenvalue_original ny B L]
  exact actual_same_flavor_reciprocal_handle ny B nc nt C z.val z.property.1.2.2.1 z.property.1.2.2.2

theorem actual_same_flavor_reciprocal_complete_universal_signed_index (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (nc:c≠0)(nt:τ≠0)(C:c^k=τ):
    actualUniversalOddGenusIndex N k (actualSameFlavorReciprocalTau k Y τ) ny B H 1=
      actualUniversalOddGenusIndex N k τ ny B H 1:=by
  rw [actual_universal_odd_genus_index_power_sum ny B,actual_universal_odd_genus_index_power_sum ny B]
  simp only [pow_one]
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  letI:Fintype (Quotient (activeWeylSetoid N k (actualSameFlavorReciprocalTau k Y τ) Y)):=
    @Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k (actualSameFlavorReciprocalTau k Y τ) ny B)
  let e:=actualSameFlavorReciprocalOrbitEquiv (N:=N) ny B nc nt C
  calc
    _=∑o:Quotient (activeWeylSetoid N k τ Y),actualUniversalHandleEigenvalue ny B H (e o):=
      (Equiv.sum_comp e (actualUniversalHandleEigenvalue ny B H)).symm
    _=_:=sum_congr rfl fun o _=>actual_same_flavor_reciprocal_universal_eigenvalue ny B L nc nt C o

#print axioms actual_same_flavor_reciprocal_universal_eigenvalue
#print axioms actual_same_flavor_reciprocal_complete_universal_signed_index
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
