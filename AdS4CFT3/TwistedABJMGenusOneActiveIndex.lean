import AdS4CFT3.TwistedABJMPrincipalActiveFiniteSum
import AdS4CFT3.TwistedABJMRankTwoActiveCompactness
/-! # The genuine torus term has no determinant suppression
For g=1 the exponent of the actual gauge factor is zero.
Thus the zero-flux orbital term is exactly one, even in the
pure-Weyl extension with zero quotient gauge factor. For every
balanced integer genus-one flux, a finite nonzero matter-regular
limit has nonzero extended weight independent of its quotient
determinant. Consequently one must retain the singular-gauge
boundary hypothesis for a torus continuity/count statement;
the genus≥2 residual-vanishing mechanism cannot be invoked. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N:ℕ}

theorem genus_one_original_orbital_zero_flux(k:ℕ)(τ:ℂ)(Y H:Flavors)
    (z:CoeffPoint N):
    rootRepresentativeWeight 1 (fun _=>0) k τ Y H z=1:=by
  simp [rootRepresentativeWeight,actualAllGenusLiftedTerm]

theorem genus_one_extended_zero_flux(k:ℕ)(τ:ℂ)(Y H:Flavors)
    (z:CoeffPoint N)(p q:Fin N→ℂ):
    extendedAllGenusLiftedTerm 1 (fun _=>0) k τ Y H z p q=1:=by
  simp [extendedAllGenusLiftedTerm]

theorem genus_one_extended_matter_regular_nonzero
    (n:Fin 4→ℤ)(k:ℕ)(τ:ℂ){Y H:Flavors}(L:PhysicalHalfLift Y H)
    (z:CoeffPoint N)(p q:Fin N→ℂ)
    (P:∀i,p i^2=lowerTuple z i)(Q:∀j,q j^2=upperTuple z j)
    (nx:∀i,lowerTuple z i≠0)(ny:∀j,upperTuple z j≠0)
    (R:∀i j,regularEdge Y (lowerTuple z i) (upperTuple z j)):
    extendedAllGenusLiftedTerm 1 n k τ Y H z p q≠0:=by
  unfold extendedAllGenusLiftedTerm
  simp only [Nat.cast_one,sub_self,zpow_zero,one_mul,zero_sub]
  exact prod_ne_zero_iff.mpr (fun a _=>zpow_ne_zero _ (liftedMatterProducts_nonzero L P Q nx ny R a))

theorem principal_genus_one_limit_nonzero(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)
    {θ:Angles}(P:principalAngles θ)(z:CoeffPoint 2)
    (nx:∀i,lowerTuple z i≠0)(ny:∀j,upperTuple z j≠0)
    (R:∀i j,regularEdge (phaseFugacity θ) (lowerTuple z i) (upperTuple z j)):
    principalExtendedWeight 1 n k τ θ z≠0:=
  genus_one_extended_matter_regular_nonzero n k τ (principal_half_fugacity_valid P) z _ _
    (chosenLowerGaugeLift_square z) (chosenUpperGaugeLift_square z) nx ny R

theorem genus_one_active_orbit_zero_flux_count(N k:ℕ)(τ:ℂ)(θ:PrincipalAnglePoint):
    principalActiveIndex 1 (fun _=>0) N k τ θ=((principalActiveFinset N k τ θ).card:ℂ):=by
  unfold principalActiveIndex
  calc
    _=∑c∈principalActiveFinset N k τ θ,(1:ℂ):=by
      apply sum_congr rfl
      intro c hc
      unfold principalCoefficientWeight
      rw [dif_pos (mem_principalActiveFinset.mp hc)]
      unfold quotientOrbitalWeight
      exact genus_one_original_orbital_zero_flux _ _ _ _ _
    _=_:=by simp

theorem genus_one_original_active_index_cardinality(N k:ℕ)(τ:ℂ)(θ:PrincipalAnglePoint):
    originalActiveAllGenusIndex 1 (fun _=>0) (by simp) N k τ
      (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property) (principalHalfFugacity θ.val)=
        ((principalActiveFinset N k τ θ).card:ℂ):=by
  rw [←principal_active_index_is_original 1 (fun _=>0) (by simp)]
  exact genus_one_active_orbit_zero_flux_count N k τ θ

#print axioms genus_one_original_active_index_cardinality
#print axioms principal_genus_one_limit_nonzero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
