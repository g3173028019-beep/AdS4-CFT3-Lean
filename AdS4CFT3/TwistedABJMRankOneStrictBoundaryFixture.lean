import AdS4CFT3.TwistedABJMStrictAllGenusBoundaryIdeal
import AdS4CFT3.TwistedABJMCyclicSingleColorModes
import AdS4CFT3.TwistedABJMFiniteCollisionRows
import AdS4CFT3.TwistedABJMPrincipalDivisorSeparation
/-! # Actual abelian strict-boundary fixture at every positive level

At rank one the two node permutations are trivial and
the true full two-color logarithmic determinant is k².
The exact on-shell handle is nonzero at every
matter-regular solution, including arbitrary nonzero
topological fugacity. Hence the strict physical ideal
and the weaker nonzero-Qdet Weyl ideal both are unit
ideals at every nonzero balanced chemical tuple.

Independently, principal finite nonzero chiral boundary
limits are impossible at rank one: its unique lower
matter link would have to be simultaneously a zero and
a pole, contrary to the actual positive principal
angle condition. This is a physical exact fixture, not
a generic higher-rank extrapolation. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial Filter Matrix

theorem rank_one_regular_original_handle_nonzero {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}
    (z:CoeffPoint 1)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    handleElement k τ Y (lowerTuple z) (upperTuple z)≠0:=by
  have dk:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have J:(originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det=(k:ℂ)^2:=by
    rw [original_on_solutions S,neutral_color_jacobian]
  unfold handleElement
  rw [J,simple_cartan_den]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (pow_ne_zero _ dk))) (actual_chiralNumerator_nonzero R))
    (pow_ne_zero _ (mul_ne_zero (R.1 0) (R.2.1 0)))

theorem rank_one_strict_boundary_excluded {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y):
    strictPhysicalBoundaryExcludedAtRank 1 k τ Y:=by
  intro z R Q
  have L:Function.Injective (lowerTuple z):=fun _ _ _=>Subsingleton.elim _ _
  have U:Function.Injective (upperTuple z):=fun _ _ _=>Subsingleton.elim _ _
  have S:=zero_quotient_recovers_original ny B z R Q
  have V:OriginalRegularVacuum k τ Y z:=⟨L,U,R,S⟩
  exact ⟨L,U,(actual_handle_nonzero_iff_quotient_det ny B V).mp
    (rank_one_regular_original_handle_nonzero hk z R S)⟩

theorem rank_one_strict_boundary_exact_identity_exists {k:ℕ}(hk:0<k)(τ:ℂ){Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y):
    ∃A:WeylBoundaryEquation 1→WeylBoundaryPolynomial 1,
      ∑i:WeylBoundaryEquation 1,A i*strictPhysicalBoundaryEquations 1 k τ Y i=1:=
  (strict_physical_boundary_iff_exact_identity 1 k τ Y ny).mp (rank_one_strict_boundary_excluded hk ny B)

theorem rank_one_nonzero_weight_weyl_identity_exists(k:ℕ)(τ:ℂ)(Y:Flavors)(ny:∀a,Y a≠0):
    ∃A:WeylBoundaryEquation 1→WeylBoundaryPolynomial 1,
      ∑i:WeylBoundaryEquation 1,A i*nonzeroWeightWeylBoundaryEquations 1 k τ Y i=1:=by
  apply (pureWeyl_boundary_exclusion_iff_finite_identity 1 k τ Y ny).mp
  intro z R Q D
  exact ⟨fun _ _ _=>Subsingleton.elim _ _,fun _ _ _=>Subsingleton.elim _ _⟩

theorem principal_rank_one_finite_chiral_excluded {θ₀:Angles}(P:principalAngles θ₀)
    (k:ℕ){τ:ℂ}(nt:τ≠0):PrincipalFiniteChiralExcluded 1 k τ θ₀:=by
  intro θ x y ξ η nx nz Pθ Hθ NX NY W R S
  have HY:=phase_fugacity_continuous.continuousAt.tendsto.comp Hθ
  have H:=true_finite_limit_rows k τ (fun m=>phaseFugacity (θ m)) HY x y ξ η NX NY
    (.of_forall S) (.of_forall R)
  have E:=finite_row_has_chiral_zero_iff_pole H (phaseFugacity_nonzero θ₀) nt nx nz
  intro i j
  refine ⟨?_,?_⟩
  · intro A
    obtain ⟨j',D⟩:=(E.1 i).mp ⟨j,A⟩
    have J:j'=j:=Subsingleton.elim _ _
    rw [J] at D
    exact principal_zero_pole_separation P (nx i) ⟨A,D⟩
  · intro A
    obtain ⟨j',D⟩:=(E.1 i).mpr ⟨j,A⟩
    have J:j'=j:=Subsingleton.elim _ _
    rw [J] at D
    exact principal_zero_pole_separation P (nx i) ⟨D,A⟩

#print axioms rank_one_strict_boundary_excluded
#print axioms rank_one_strict_boundary_exact_identity_exists
#print axioms principal_rank_one_finite_chiral_excluded
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
