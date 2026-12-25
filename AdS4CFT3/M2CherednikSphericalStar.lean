import AdS4CFT3.M2CherednikExactContacts
import AdS4CFT3.M2CherednikFiniteCurrentWordSpan
/-! # Exact finite-N spherical operator product, in normalized phase coordinates
To multiply two simultaneous permutation invariants, repeat each across
the Weyl labels, perform the explicit divided-difference recursion, and
read only the identity Weyl slice. Exactly one factor 1/|S_N| is needed
in the result: two normalized inputs but only one normalized output.
The construction makes sense even at singular parameter. It computes
the entire product, with ordinary phase multiplication only its top.
This concerns multiplication in eHe, not a sphere trace functional. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (averaged)
variable {N:ℕ}

def combinedVacua (c:ℂ)(P Q:Phase N):Coefficients N:=contactProduct c (uniform P) (uniform Q)

/-- Extraction of the identity permutation coefficient after all contacts. -/
def sphereStar (c:ℂ)(P Q:Phase N):Phase N:=
  (Fintype.card (Group N):ℂ)⁻¹ • phaseData (combinedVacua c P Q)

theorem raw_physical (c:ℂ)(P:Phase N)(p:phaseInvariant P):
    normalAction N c (uniform P)∈physicalCarrier N c:=
  (carrier_iff c _).mpr ⟨ordered_implies_generated c ⟨uniform P,rfl⟩,
    (physical_pbw_criterion c _).mpr ⟨uniform_saturated P,p⟩⟩

theorem combined_is_spherical (c:ℂ)(P Q:Phase N)(p:phaseInvariant P)(q:phaseInvariant Q):
    saturated (combinedVacua c P Q)∧simultaneous (combinedVacua c P Q):=by
  apply (physical_pbw_criterion c _).mp
  apply ((carrier_iff c _).mp ?_).2
  rw [combinedVacua,calculate_composition]
  exact physical_composition c (raw_physical c P p) (raw_physical c Q q)

theorem star_is_invariant (c:ℂ)(P Q:Phase N)(p:phaseInvariant P)(q:phaseInvariant Q):
    phaseInvariant (sphereStar c P Q):=
  scale_invariant _ _ (combined_is_spherical c P Q p q).2

theorem actual_spherical_star (c:ℂ)(P Q:Phase N)(p:phaseInvariant P)(q:phaseInvariant Q):
    normalizedMap N c (sphereStar c P Q)=normalizedMap N c P*normalizedMap N c Q:=by
  let z:ℂ:=(Fintype.card (Group N):ℂ)⁻¹
  rw [sphereStar,map_smul]
  change z • (z • normalAction N c (uniform (phaseData (combinedVacua c P Q))))=
    (z • normalAction N c (uniform P))*(z • normalAction N c (uniform Q))
  rw [recover_saturated _ (combined_is_spherical c P Q p q).1,combinedVacua,
    calculate_composition,smul_mul_assoc,mul_smul_comm]

theorem sphere_star_associative (c:ℂ)(P Q R:Phase N)
    (p:phaseInvariant P)(q:phaseInvariant Q)(r:phaseInvariant R):
    sphereStar c (sphereStar c P Q) R=sphereStar c P (sphereStar c Q R):=by
  apply normalized_coordinates_injective c
  rw [actual_spherical_star c _ _ (star_is_invariant c P Q p q) r,
    actual_spherical_star c _ _ p (star_is_invariant c Q R q r),
    actual_spherical_star c P Q p q,actual_spherical_star c Q R q r,mul_assoc]

theorem sphere_star_unital (c:ℂ)(P:Phase N)(p:phaseInvariant P):
    sphereStar c 1 P=P∧sphereStar c P 1=P:=by
  have h:normalizedMap N c (1:Phase N)=averaged N:=normalized_unit c
  obtain ⟨l,r⟩:=unit_on_physical c _ (normalized_physical c P p)
  constructor
  · apply normalized_coordinates_injective c;rw [actual_spherical_star c _ _ invariant_one p,h,l]
  · apply normalized_coordinates_injective c;rw [actual_spherical_star c _ _ p invariant_one,h,r]

theorem full_symbol_of_product (c:ℂ)(P Q R:Phase N)(p:phaseInvariant P)(q:phaseInvariant Q):
    normalizedMap N c R=normalizedMap N c P*normalizedMap N c Q ↔ R=sphereStar c P Q:=by
  rw [←actual_spherical_star c P Q p q];exact (normalized_coordinates_injective c).eq_iff

/-- Already at order zero this is ordinary multiplication exactly, with
no implied commutativity for momentum-dependent pairs. -/
theorem zero_contact_on_left (c:ℂ)(P Q:Phase N)(p:phaseInvariant P)(q:phaseInvariant Q)
    (h:momentumBound P 0):sphereStar c P Q=P*Q:=by
  apply normalized_coordinates_injective c
  rw [actual_spherical_star c P Q p q];exact bottom_product_exact c P Q h q

theorem explicit_star_filtered (c:ℂ)(P Q:Phase N)(p:phaseInvariant P)(q:phaseInvariant Q)
    {a b:ℕ}(pa:momentumBound P a)(qb:momentumBound Q b):
    momentumBound (sphereStar c P Q) (a+b):=by
  apply (normalized_order_iff c _ _).mp
  rw [actual_spherical_star c P Q p q];exact actual_filtered_product c a b (normalized_order c P pa) (normalized_order c Q qb)

theorem explicit_star_top (c:ℂ)(P Q:Phase N)(p:phaseInvariant P)(q:phaseInvariant Q)
    {a b:ℕ}(pa:momentumBound P a)(qb:momentumBound Q b):
    normalizedMap N c (sphereStar c P Q-P*Q)∈strictlyBelow N c (a+b):=by
  rw [map_sub,actual_spherical_star c P Q p q];exact strict_principal_product c P Q pa qb q

/-- Indistinguishability on physical wavefunctions is an exact equality
of the computed polynomial product, not a statement modulo filtration. -/
theorem physical_product_unique (c:ℂ)(P Q R:Phase N)
    (p:phaseInvariant P)(q:phaseInvariant Q)(r:phaseInvariant R)
    (test:∀F:State N,F.IsSymmetric→
      (normalizedMap N c P*normalizedMap N c Q) F=normalizedMap N c R F):
    sphereStar c P Q=R:=by
  apply normalized_coordinates_injective c
  apply (physical_states_distinguish
    ((carrier_iff c _).mp (normalized_physical c _ (star_is_invariant c P Q p q))).2
    ((carrier_iff c _).mp (normalized_physical c R r)).2).mp
  intro F h;rw [actual_spherical_star c P Q p q];exact test F h

#print axioms actual_spherical_star
#print axioms physical_product_unique
#print axioms explicit_star_top
end AdS4CFT3.M2CherednikPBW
