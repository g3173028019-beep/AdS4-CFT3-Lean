import AdS4CFT3.TwistedABJMStrictAllGenusBoundaryIdeal
import AdS4CFT3.TwistedABJMPrincipalGeneralStrictAllGenus
import AdS4CFT3.TwistedABJMPrincipalGeneralIndexContinuity
/-! # Actual full signed index continuity from the exact algebraic boundary certificates

All rank and genus distinctions now reach the true
original physical Weyl-orbit sum. At g≥2 the exact
nonzero-handle Weyl ideal witness suffices. At all genus,
the strict physical boundary ideal witness is stronger
and also gives local constancy of the genus-one zero-flux
active index and cardinal count. The remaining radial
nonescape and finite chiral exclusions are expressly
the same microscopic hypotheses as in the original
continuity theorems.

No certificate witness or arbitrary-rank chiral
exclusion is asserted by these interface theorems. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Filter

theorem full_original_index_continuous_from_nonzero_weight_ideal_identity
    (g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0)(θ:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ.val)
    (A:WeylBoundaryEquation N→WeylBoundaryPolynomial N)
    (I:∑i:WeylBoundaryEquation N,A i*nonzeroWeightWeylBoundaryEquations N k τ (phaseFugacity θ.val) i=1):
    ContinuousAt (fun p:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn N k τ
      (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property) (principalHalfFugacity p.val)) θ:=
  original_active_principal_general_continuous g hg n Bn hN hk nt θ NR Ch
    (pureWeyl_boundary_exclusion_from_exact_identity N k τ (phaseFugacity θ.val)
      (phaseFugacity_nonzero θ.val) A I)

theorem full_original_all_genus_index_continuous_from_strict_ideal_identity
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0)(θ:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ.val)
    (A:WeylBoundaryEquation N→WeylBoundaryPolynomial N)
    (I:∑i:WeylBoundaryEquation N,A i*strictPhysicalBoundaryEquations N k τ (phaseFugacity θ.val) i=1):
    ContinuousAt (fun p:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn N k τ
      (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property) (principalHalfFugacity p.val)) θ:=
  strict_general_original_active_sum_continuous g n Bn hN hk nt θ NR Ch
    ((strict_physical_boundary_iff_exact_identity N k τ (phaseFugacity θ.val)
      (phaseFugacity_nonzero θ.val)).mpr ⟨A,I⟩)

theorem full_active_orbit_card_locally_constant_from_strict_ideal_identity
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0)(θ:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ.val)
    (A:WeylBoundaryEquation N→WeylBoundaryPolynomial N)
    (I:∑i:WeylBoundaryEquation N,A i*strictPhysicalBoundaryEquations N k τ (phaseFugacity θ.val) i=1):
    ∀ᶠp in 𝓝 θ,(principalActiveFinset N k τ p).card=(principalActiveFinset N k τ θ).card:=
  strict_general_active_card_locally_constant hN hk nt θ NR Ch
    ((strict_physical_boundary_iff_exact_identity N k τ (phaseFugacity θ.val)
      (phaseFugacity_nonzero θ.val)).mpr ⟨A,I⟩)

theorem original_torus_zero_flux_index_locally_constant_from_strict_identity
    {N k:ℕ}(hN:0<N)(hk:0<k){τ:ℂ}(nt:τ≠0)(θ:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ.val) τ k N)
    (Ch:PrincipalFiniteChiralExcluded N k τ θ.val)
    (A:WeylBoundaryEquation N→WeylBoundaryPolynomial N)
    (I:∑i:WeylBoundaryEquation N,A i*strictPhysicalBoundaryEquations N k τ (phaseFugacity θ.val) i=1):
    ∀ᶠp in 𝓝 θ,originalActiveAllGenusIndex 1 (fun _=>0) (by simp) N k τ
      (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property) (principalHalfFugacity p.val)=
      originalActiveAllGenusIndex 1 (fun _=>0) (by simp) N k τ
      (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property) (principalHalfFugacity θ.val):=by
  filter_upwards [full_active_orbit_card_locally_constant_from_strict_ideal_identity hN hk nt θ NR Ch A I] with p H
  rw [genus_one_original_active_index_cardinality,genus_one_original_active_index_cardinality,H]

#print axioms full_original_index_continuous_from_nonzero_weight_ideal_identity
#print axioms full_original_all_genus_index_continuous_from_strict_ideal_identity
#print axioms original_torus_zero_flux_index_locally_constant_from_strict_identity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
