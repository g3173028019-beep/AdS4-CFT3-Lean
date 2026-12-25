import AdS4CFT3.TwistedABJMActualFlavorReflectionRamondWeights
import AdS4CFT3.TwistedABJMActualAllGenusSupportEntropy
/-! # Full physical index functional covariance on the flavor torus

All original active Weyl roots are bijected between the
nonzero balanced source data (Y,τ) and reflected (Y',τ').
The inverse uses -c and reflects both parameter sets back.
Reflected integral flux is n' and reflected physical half
lift H'. The exact original finite **signed** all-genus sum
satisfies
   Z_{g,n'}(Y',τ';H')=[(-1)^(N²)]^(n₀+n₁) Z_{g,n}(Y,τ;H).
Not an assertion of sign coherence or of saddle dominance.
In particular generic Y does not give a same-point
cancellation, because flavor and flux arguments change.
This is an exact functional relation, with the earlier
paired principal-angle cancellation precisely a fixed-locus
consequence. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{Y H:Flavors}{τ c:ℂ}

def jointHalfTurnRoot(ny:∀a,Y a≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (z:ActiveOriginalPoint N k τ Y):
    ActiveOriginalPoint N k (halfTurnHolonomy k τ) (halfTurnFlavorReflection Y):=
  ⟨halfTurnPairedInversionPoint c z.val,joint_half_turn_active ny nc nt C z.property⟩

def jointHalfTurnReverseRoot(ny:∀a,Y a≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (z:ActiveOriginalPoint N k (halfTurnHolonomy k τ) (halfTurnFlavorReflection Y)):
    ActiveOriginalPoint N k τ Y:=
  ⟨halfTurnPairedInversionPoint (-c) z.val,by
    have A:=joint_half_turn_active (half_turn_flavor_reflection_nonzero ny) (neg_ne_zero.mpr nc)
      (half_turn_holonomy_nonzero nt) (half_turn_holonomy_negative_compensation nt C) z.property
    simpa only [half_turn_holonomy_twice,half_turn_flavor_reflection_twice] using A⟩

def jointHalfTurnOrbitEquiv(ny:∀a,Y a≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹):
    Quotient (activeWeylSetoid N k τ Y)≃
      Quotient (activeWeylSetoid N k (halfTurnHolonomy k τ) (halfTurnFlavorReflection Y)) where
  toFun:=Quotient.map (jointHalfTurnRoot ny nc nt C) (by
    intro z w E
    exact (activeWeylSetoid_is_original_permutation _ _).mpr
      (half_turn_paired_inversion_weyl c ((activeWeylSetoid_is_original_permutation z w).mp E)))
  invFun:=Quotient.map (jointHalfTurnReverseRoot ny nc nt C) (by
    intro z w E
    exact (activeWeylSetoid_is_original_permutation _ _).mpr
      (half_turn_paired_inversion_weyl (-c) ((activeWeylSetoid_is_original_permutation z w).mp E)))
  left_inv:=by
    intro z
    refine Quotient.inductionOn z ?_
    intro z
    apply congrArg (Quotient.mk (activeWeylSetoid N k τ Y))
    apply Subtype.ext
    exact half_turn_cross_holonomy_reverse_point nc z.val z.property.1.2.2.1.1 z.property.1.2.2.1.2.1
  right_inv:=by
    intro z
    refine Quotient.inductionOn z ?_
    intro z
    apply congrArg (Quotient.mk (activeWeylSetoid N k (halfTurnHolonomy k τ) (halfTurnFlavorReflection Y)))
    apply Subtype.ext
    have E:=half_turn_cross_holonomy_reverse_point (neg_ne_zero.mpr nc) z.val
      z.property.1.2.2.1.1 z.property.1.2.2.1.2.1
    change halfTurnPairedInversionPoint c (halfTurnPairedInversionPoint (-c) z.val)=z.val
    simpa only [neg_neg] using E

theorem joint_half_turn_root_weight (ny:∀a,Y a≠0)(L:PhysicalHalfLift Y H)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    rootRepresentativeWeight g (halfTurnFluxReflection n) k (halfTurnHolonomy k τ)
      (halfTurnFlavorReflection Y) (halfTurnHalfLiftReflection H) (halfTurnPairedInversionPoint c z)=
    halfTurnGeneralFluxPhase N n*rootRepresentativeWeight g n k τ Y H z:=by
  obtain ⟨μ,M⟩:=exists_complex_square_root c
  have nm:μ≠0:=fun E=>nc (by rw [←M,E,zero_pow (by decide)])
  let x:=chosenLowerGaugeLift z
  let y:=chosenUpperGaugeLift z
  let x':Fin N→ℂ:=fun i=>μ/y i
  let y':Fin N→ℂ:=fun j=>I*μ/x j
  let v:=halfTurnPairedInversionPoint c z
  have nx:∀i,x i≠0:=fun i E=>R.1 i (by rw [←chosenLowerGaugeLift_square z i,show chosenLowerGaugeLift z i=0 from E,zero_pow (by decide)])
  have ny':∀j,y j≠0:=fun j E=>R.2.1 j (by rw [←chosenUpperGaugeLift_square z j,show chosenUpperGaugeLift z j=0 from E,zero_pow (by decide)])
  have P:∀i,x' i^2=lowerTuple v i:=by
    intro i
    change (μ/y i)^2=c/upperTuple z i
    rw [div_pow,M,chosenUpperGaugeLift_square]
  have Q:∀j,y' j^2=upperTuple v j:=by
    intro j
    change (I*μ/x j)^2= -c/lowerTuple z j
    rw [div_pow,mul_pow,Complex.I_sq,M,neg_one_mul,chosenLowerGaugeLift_square]
  have nx':∀i,x' i≠0:=fun i=>div_ne_zero nm (ny' i)
  have ny'':∀j,y' j≠0:=fun j=>div_ne_zero (mul_ne_zero Complex.I_ne_zero nm) (nx j)
  have E:=actual_all_genus_independent_gauge_lifts g (halfTurnFluxReflection n)
    (half_turn_flux_reflection_balanced Bn) k (halfTurnHolonomy k τ) (halfTurnFlavorReflection Y)
    (halfTurnHalfLiftReflection H) v x' (chosenLowerGaugeLift v) y'
    (chosenUpperGaugeLift v) (fun i=>(chosenLowerGaugeLift_square v i).trans (P i).symm)
    (fun j=>(chosenUpperGaugeLift_square v j).trans (Q j).symm) nx' ny''
  unfold rootRepresentativeWeight
  change actualAllGenusLiftedTerm g (halfTurnFluxReflection n) k (halfTurnHolonomy k τ) _ _ v
    (chosenLowerGaugeLift v) (chosenUpperGaugeLift v)=_
  rw [E]
  exact joint_half_turn_lifted_weight ny L nc nt C nm g n Bn z R S x y nx ny'

theorem joint_half_turn_orbit_weight (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (o:Quotient (activeWeylSetoid N k τ Y)):
    physicalWeylOrbitalWeight g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn)
      (half_turn_flavor_reflection_nonzero ny) (half_turn_flavor_reflection_balanced B) (halfTurnHalfLiftReflection H)
      (jointHalfTurnOrbitEquiv ny nc nt C o)=
    halfTurnGeneralFluxPhase N n*physicalWeylOrbitalWeight g n Bn ny B H o:=by
  refine Quotient.inductionOn o ?_
  intro z
  exact joint_half_turn_root_weight ny L nc nt C g n Bn z.val z.property.1.2.2.1 z.property.1.2.2.2

theorem joint_half_turn_full_index_covariance (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(nt:τ≠0)(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    originalActiveAllGenusIndex g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn) N k
      (halfTurnHolonomy k τ) (half_turn_flavor_reflection_nonzero ny) (half_turn_flavor_reflection_balanced B)
      (halfTurnHalfLiftReflection H)=
      halfTurnGeneralFluxPhase N n*originalActiveAllGenusIndex g n Bn N k τ ny B H:=by
  obtain ⟨c,nc,C⟩:=half_turn_paired_compensation_exists hk nt
  let Y':=halfTurnFlavorReflection Y
  let τ':=halfTurnHolonomy k τ
  let ny':=half_turn_flavor_reflection_nonzero ny
  let B':=half_turn_flavor_reflection_balanced B
  let H':=halfTurnHalfLiftReflection H
  let n':=halfTurnFluxReflection n
  let Bn':=half_turn_flux_reflection_balanced Bn
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let X':=Quotient (activeWeylSetoid N k τ' Y')
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  letI:Fintype X':=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ' ny' B')
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let w':X'→ℂ:=physicalWeylOrbitalWeight g n' Bn' ny' B' H'
  let e:X≃X':=jointHalfTurnOrbitEquiv ny nc nt C
  unfold originalActiveAllGenusIndex
  change (∑o:X',w' o)=halfTurnGeneralFluxPhase N n*(∑o:X,w o)
  calc
    _=∑o:X,w' (e o):=(Equiv.sum_comp e w').symm
    _=_:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro o _
      exact joint_half_turn_orbit_weight ny B L nc nt C g n Bn o

theorem joint_half_turn_card_equal (ny:∀a,Y a≠0)(nt:τ≠0)(hk:0<k):
    actualActiveOrbitCard N k (halfTurnHolonomy k τ) (halfTurnFlavorReflection Y)=actualActiveOrbitCard N k τ Y:=by
  obtain ⟨c,nc,C⟩:=half_turn_paired_compensation_exists hk nt
  exact (Nat.card_congr (jointHalfTurnOrbitEquiv (N:=N) ny nc nt C)).symm

#print axioms joint_half_turn_orbit_weight
#print axioms joint_half_turn_full_index_covariance
#print axioms joint_half_turn_card_equal
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
