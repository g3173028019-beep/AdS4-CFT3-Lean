import AdS4CFT3.TwistedABJMActualSignedPressureRemainingConditions
/-! # Exact physical chemical half-lift covariance of the full index

The physical Cartan lift choice was already eliminated, but
chemical half-fugacity lifts are different physical angle
branches. For two valid lifts H,H' of the same Y, every
ratio e_a=H'_a/H_a has square one. A true Ramond letter is
therefore multiplied by e_a under this change, and its complete
N² pair product by e_a^(N²). The all-genus orbital weight
changes by one globally constant signed factor

         ∏_a [e_a^(N²)]^(1−g−n_a).

It has unit norm and is independent of the active root, so the
entire original signed index transforms covariantly, while
absolute weights, the absolute budget and |Z| are invariant.
In particular an exact physical cancellation at a chosen valid
half lift holds for every other valid half lift of the same
fugacities. This is not automatic invariance of the signed
index itself: the global branch sign is retained. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H H':Flavors}

def chemicalHalfLiftSign(H H':Flavors)(a:Fin 4):ℂ:=H' a/H a

theorem chemical_half_lift_sign_square (L:PhysicalHalfLift Y H)(L':PhysicalHalfLift Y H')(a:Fin 4):
    (chemicalHalfLiftSign H H' a)^2=1:=by
  unfold chemicalHalfLiftSign
  rw [div_pow,L'.1 a,←L.1 a,div_self (pow_ne_zero _ (half_lift_nonzero L a))]

theorem chemical_half_lift_sign_norm (L:PhysicalHalfLift Y H)(L':PhysicalHalfLift Y H')(a:Fin 4):
    ‖chemicalHalfLiftSign H H' a‖=1:=by
  obtain E|E:=sq_eq_one_iff.mp (chemical_half_lift_sign_square L L' a) <;>simp [E]

theorem chemical_half_lift_sign_product (L:PhysicalHalfLift Y H)(L':PhysicalHalfLift Y H'):
    ∏a:Fin 4,chemicalHalfLiftSign H H' a=1:=by
  unfold chemicalHalfLiftSign
  rw [prod_div_distrib,L.2,L'.2,div_self (neg_ne_zero.mpr one_ne_zero)]

theorem chemical_halfRatio_sign (L:PhysicalHalfLift Y H)(x y:ℂ)(a:Fin 4):
    physicalHalfRatio H' x y a=chemicalHalfLiftSign H H' a*physicalHalfRatio H x y a:=by
  have E:chemicalHalfLiftSign H H' a*H a=H' a:=div_mul_cancel₀ _ (half_lift_nonzero L a)
  unfold physicalHalfRatio
  split_ifs <;>rw [←mul_assoc,E]

theorem chemical_lifted_ramond_sign (L:PhysicalHalfLift Y H)(L':PhysicalHalfLift Y H')(x y:ℂ)(a:Fin 4):
    liftedRamond H' x y a=chemicalHalfLiftSign H H' a*liftedRamond H x y a:=by
  unfold liftedRamond
  dsimp only
  rw [chemical_halfRatio_sign L,mul_pow,chemical_half_lift_sign_square L L',one_mul,mul_div_assoc]

theorem chemical_lifted_matter_products_sign (L:PhysicalHalfLift Y H)(L':PhysicalHalfLift Y H')
    (x y:Fin N→ℂ)(a:Fin 4):
    liftedMatterProducts H' x y a=(chemicalHalfLiftSign H H' a)^(N*N)*liftedMatterProducts H x y a:=by
  unfold liftedMatterProducts
  simp_rw [chemical_lifted_ramond_sign L L',prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul]

def chemicalHalfLiftIndexPhase(g:ℕ)(n:Fin 4→ℤ)(N:ℕ)(H H':Flavors):ℂ:=
  ∏a:Fin 4,((chemicalHalfLiftSign H H' a)^(N*N))^(1-(g:ℤ)-n a)

theorem chemical_half_lift_index_phase_norm (L:PhysicalHalfLift Y H)(L':PhysicalHalfLift Y H')
    (g:ℕ)(n:Fin 4→ℤ)(N:ℕ):‖chemicalHalfLiftIndexPhase g n N H H'‖=1:=by
  unfold chemicalHalfLiftIndexPhase
  rw [norm_prod]
  simp [norm_zpow,norm_pow,chemical_half_lift_sign_norm L L']

theorem chemical_half_lift_index_phase_square (L:PhysicalHalfLift Y H)(L':PhysicalHalfLift Y H')
    (g:ℕ)(n:Fin 4→ℤ)(N:ℕ):(chemicalHalfLiftIndexPhase g n N H H')^2=1:=by
  unfold chemicalHalfLiftIndexPhase
  rw [←prod_pow]
  apply prod_eq_one
  intro a _
  obtain E|E:=sq_eq_one_iff.mp (chemical_half_lift_sign_square L L' a)
  · simp [E]
  · rw [E,←zpow_natCast,←zpow_mul,mul_comm (1-(g:ℤ)-n a) (2:ℤ),zpow_mul,zpow_natCast,
      ←pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow,one_zpow]

theorem actual_chemical_half_lifted_term_covariance (L:PhysicalHalfLift Y H)(L':PhysicalHalfLift Y H')
    (g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)(z:CoeffPoint N)(x y:Fin N→ℂ):
    actualAllGenusLiftedTerm g n k τ Y H' z x y=
      chemicalHalfLiftIndexPhase g n N H H'*actualAllGenusLiftedTerm g n k τ Y H z x y:=by
  unfold actualAllGenusLiftedTerm chemicalHalfLiftIndexPhase
  simp_rw [chemical_lifted_matter_products_sign L L',mul_zpow,prod_mul_distrib]
  ring

theorem actual_chemical_half_lift_orbital_covariance (L:PhysicalHalfLift Y H)(L':PhysicalHalfLift Y H')
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(ny:∀a,Y a≠0)(B:balanced Y)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    physicalWeylOrbitalWeight g n Bn ny B H' o=
      chemicalHalfLiftIndexPhase g n N H H'*physicalWeylOrbitalWeight g n Bn ny B H o:=by
  refine Quotient.inductionOn o ?_
  intro z
  exact actual_chemical_half_lifted_term_covariance L L' g n k τ z.val
    (chosenLowerGaugeLift z.val) (chosenUpperGaugeLift z.val)

theorem actual_chemical_half_lift_full_index_covariance (L:PhysicalHalfLift Y H)(L':PhysicalHalfLift Y H')
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(ny:∀a,Y a≠0)(B:balanced Y):
    originalActiveAllGenusIndex g n Bn N k τ ny B H'=
      chemicalHalfLiftIndexPhase g n N H H'*originalActiveAllGenusIndex g n Bn N k τ ny B H:=by
  unfold originalActiveAllGenusIndex
  simp_rw [actual_chemical_half_lift_orbital_covariance L L' g n Bn ny B]
  rw [mul_sum]

theorem actual_chemical_half_lift_absolute_sum_invariant (L:PhysicalHalfLift Y H)(L':PhysicalHalfLift Y H')
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(ny:∀a,Y a≠0)(B:balanced Y):
    actualAllGenusAbsoluteSum g n Bn N k τ ny B H'=actualAllGenusAbsoluteSum g n Bn N k τ ny B H:=by
  unfold actualAllGenusAbsoluteSum
  simp_rw [actual_chemical_half_lift_orbital_covariance L L' g n Bn ny B,norm_mul,chemical_half_lift_index_phase_norm L L',one_mul]

theorem actual_chemical_half_lift_full_signed_modulus_invariant (L:PhysicalHalfLift Y H)(L':PhysicalHalfLift Y H')
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(ny:∀a,Y a≠0)(B:balanced Y):
    ‖originalActiveAllGenusIndex g n Bn N k τ ny B H'‖=‖originalActiveAllGenusIndex g n Bn N k τ ny B H‖:=by
  rw [actual_chemical_half_lift_full_index_covariance L L' g n Bn ny B,norm_mul,
    chemical_half_lift_index_phase_norm L L',one_mul]

#print axioms chemical_half_lift_index_phase_square
#print axioms actual_chemical_half_lift_full_index_covariance
#print axioms actual_chemical_half_lift_full_signed_modulus_invariant
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
