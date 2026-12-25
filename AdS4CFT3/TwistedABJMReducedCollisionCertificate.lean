import AdS4CFT3.TwistedABJMReducedCollisionSlopeTest
import AdS4CFT3.TwistedABJMRankTwoActiveIndexContinuity
/-! # Explicit finite polynomial condition for full physical Weyl exclusion
For each allowed ratio product ζ, compute gcd(P,P_slope) at both
nodes. If every such gcd divides a positive power of the
respective true cleared matter denominator, no regular common
root exists. The earlier exact one-node reduction and two-node
collision obstruction then imply that every matter-regular
rank-two quotient zero has distinct roots. Hence the physical
g≥2 local signed-sum theorem follows from finite polynomial
certificates, instead of a qualitative root-exclusion assumption.
Existence of these certificates on the entire chamber is not
asserted. -/
noncomputable section
open scoped Classical Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Finset

theorem gcd_power_den_excludes_common_regular_root(p q d:ℂ[X])(m:ℕ)(H:gcd p q∣d^m)
    (r:ℂ)(P:p.eval r=0)(Q:q.eval r=0):d.eval r=0:=by
  have G:X-C r∣gcd p q:=dvd_gcd (dvd_iff_isRoot.mpr P) (dvd_iff_isRoot.mpr Q)
  have E: (d^m).eval r=0:=eval_eq_zero_of_dvd_of_eval_eq_zero (G.trans H) (by simp)
  rw [eval_pow] at E
  exact by_contra (fun nz=>pow_ne_zero _ nz E)

def rankTwoCollisionGcdCertificate(k:ℕ)(τ:ℂ)(Y:Flavors):Prop:=
  ∀ζ:ℂ,τ^2*ζ^k=1→
    (∃m:ℕ,gcd (lowerCollisionRowPolynomial k τ Y ζ) (lowerCollisionSlopePolynomial k τ Y ζ)∣
      (lowerCollisionRowDen Y ζ)^m)∧
    (∃m:ℕ,gcd (upperCollisionRowPolynomial k τ Y ζ) (upperCollisionSlopePolynomial k τ Y ζ)∣
      (upperCollisionRowDen Y ζ)^m)

theorem noninjective_rank_two_same_root(x:Fin 2→ℂ)(H:¬Function.Injective x):
    x 0=x 1:=by
  obtain ⟨j,ne,E⟩:=rank_two_noninjective_every_repeated x H 0
  fin_cases j
  · exact False.elim (ne rfl)
  · exact E

theorem rank_two_collision_gcd_excludes_matter_regular_repeated_roots
    {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (H:rankTwoCollisionGcdCertificate k τ Y)(z:CoeffPoint 2)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0):
    Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z):=by
  constructor
  · by_contra ne
    obtain ⟨ζ,r,E,P,F,D⟩:=lower_physical_collision_common_polynomial_root hk ny B z R Q
      (noninjective_rank_two_same_root _ ne)
    obtain ⟨m,h⟩:=(H ζ E).1
    exact D (gcd_power_den_excludes_common_regular_root _ _ _ m h r P F)
  · by_contra ne
    obtain ⟨ζ,r,E,P,F,D⟩:=upper_physical_collision_common_polynomial_root hk ny B z R Q
      (noninjective_rank_two_same_root _ ne)
    obtain ⟨m,h⟩:=(H ζ E).2
    exact D (gcd_power_den_excludes_common_regular_root _ _ _ m h r P F)

theorem rank_two_collision_gcd_implies_pureWeyl_exclusion {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(H:rankTwoCollisionGcdCertificate k τ Y):
    pureWeylBoundaryExcluded k τ Y:=
  fun z R Q _=>rank_two_collision_gcd_excludes_matter_regular_repeated_roots hk ny B H z R Q

theorem rank_two_principal_signed_index_continuous_of_gcd
    (g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)(θ₀:PrincipalAnglePoint)
    (NR:¬boundedDegreeResonance (phaseFugacity θ₀.val) τ k 2)
    (H:rankTwoCollisionGcdCertificate k τ (phaseFugacity θ₀.val)):
    ContinuousAt (fun θ:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 2 k τ
      (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property)
      (principalHalfFugacity θ.val)) θ₀:=
  original_active_principal_rank_two_continuous g hg n Bn hk nt θ₀ NR
    (rank_two_collision_gcd_implies_pureWeyl_exclusion hk (phaseFugacity_nonzero θ₀.val)
      (phaseFugacity_balanced θ₀.property) H)

#print axioms rank_two_collision_gcd_excludes_matter_regular_repeated_roots
#print axioms rank_two_principal_signed_index_continuous_of_gcd
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
