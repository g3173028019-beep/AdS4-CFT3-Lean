import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorIndex
import AdS4CFT3.TwistedABJMActualFlavorReflectionFullIndex
/-! # True flavor half-turn of relative determinant sectors

For the original paired inversion (x,y)↦(c/y,-c/x), the
actual ratio of Cartan determinants changes by (-1)^N.
When the topological parameter changes by (-1)^k, choose
the transformed normalization -a; then the normalized
determinant label is unchanged. With the same a (in particular
at even level where the holonomy is unchanged), labels instead
transform by (-1)^N. The exact sector signed sums inherit the
physical reflected flux phase, and determinant moments inherit
an additional (-1)^(Nm) with same normalization. No positivity
or nonzero assumption is made on the sector sums. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ c:ℂ}{Y H:Flavors}

theorem actual_relative_det_half_turn(nc:c≠0)(z:CoeffPoint N)
    (nx:∀i,lowerTuple z i≠0)(ny:∀j,upperTuple z j≠0):
    actualRelativeCartanDet (halfTurnPairedInversionPoint c z)=(-1:ℂ)^N*actualRelativeCartanDet z:=by
  unfold actualRelativeCartanDet
  simp_rw [half_turn_paired_inversion_lower,half_turn_paired_inversion_upper]
  simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [show (-c)^N=(-1:ℂ)^N*c^N by rw [←mul_pow,neg_one_mul]]
  have X:(∏i:Fin N,lowerTuple z i)≠0:=prod_ne_zero_iff.mpr fun i _=>nx i
  have Z:(∏j:Fin N,upperTuple z j)≠0:=prod_ne_zero_iff.mpr fun j _=>ny j
  field_simp [X,Z,pow_ne_zero N nc]

theorem actual_orbital_relative_det_half_turn(ny:∀a,Y a≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    actualOrbitalRelativeDet (jointHalfTurnOrbitEquiv ny nc nt C o)=(-1:ℂ)^N*actualOrbitalRelativeDet o:=by
  refine Quotient.inductionOn o ?_
  intro z
  exact actual_relative_det_half_turn nc z.val z.property.1.2.2.1.1 z.property.1.2.2.1.2.1

theorem actual_normalized_det_half_turn_same_choice(ny:∀a,Y a≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (a:ℂ)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualNormalizedRelativeDet a (jointHalfTurnOrbitEquiv ny nc nt C o)=(-1:ℂ)^N*actualNormalizedRelativeDet a o:=by
  unfold actualNormalizedRelativeDet
  rw [actual_orbital_relative_det_half_turn ny nc nt C]
  ring

theorem actual_normalized_det_half_turn_matched_choice(ny:∀a,Y a≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (a:ℂ)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualNormalizedRelativeDet (-a) (jointHalfTurnOrbitEquiv ny nc nt C o)=actualNormalizedRelativeDet a o:=by
  unfold actualNormalizedRelativeDet
  rw [actual_orbital_relative_det_half_turn ny nc nt C,neg_pow]
  have E:((-1:ℂ)^N)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow]
  calc
    _=((-1:ℂ)^N)^2*(a^N*actualOrbitalRelativeDet o):=by ring
    _=_:=by rw [E,one_mul]

theorem actual_half_turn_normalization_choice {a:ℂ}(A:a^k=τ):
    (-a)^k=halfTurnHolonomy k τ:=by rw [neg_pow,A,halfTurnHolonomy]

theorem actual_half_turn_det_inserted_transport(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a:ℂ)(F:ℂ→ℂ):
    actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=halfTurnHolonomy k τ)
      g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn) (half_turn_flavor_reflection_nonzero ny)
      (half_turn_flavor_reflection_balanced B) (halfTurnHalfLiftReflection H)
      (fun o=>F (actualNormalizedRelativeDet a o))=
    halfTurnGeneralFluxPhase N n*actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H
      (fun o=>F ((-1:ℂ)^N*actualNormalizedRelativeDet a o)):=by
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
  unfold actualAllGenusInsertedIndex
  change (∑o:X',F (actualNormalizedRelativeDet a o)*w' o)=
    halfTurnGeneralFluxPhase N n*(∑o:X,F ((-1:ℂ)^N*actualNormalizedRelativeDet a o)*w o)
  calc
    _=∑o:X,F (actualNormalizedRelativeDet a (e o))*w' (e o):=
      (Equiv.sum_comp e (fun q=>F (actualNormalizedRelativeDet a q)*w' q)).symm
    _=_:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro o _
      rw [show w' (e o)=halfTurnGeneralFluxPhase N n*w o from joint_half_turn_orbit_weight ny B L nc nt C g n Bn o,
        show actualNormalizedRelativeDet a (e o)=(-1:ℂ)^N*actualNormalizedRelativeDet a o from
          actual_normalized_det_half_turn_same_choice ny nc nt C a o]
      ring

theorem actual_half_turn_det_sector_covariance(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a ρ:ℂ):
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=halfTurnHolonomy k τ)
      g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn) (half_turn_flavor_reflection_nonzero ny)
      (half_turn_flavor_reflection_balanced B) (halfTurnHalfLiftReflection H) a ((-1:ℂ)^N*ρ)=
    halfTurnGeneralFluxPhase N n*actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ:=by
  have E:=actual_half_turn_det_inserted_transport ny B L nc nt C g n Bn a
    (fun D=>if D=(-1:ℂ)^N*ρ then 1 else 0) (N:=N)
  unfold actualDeterminantSectorIndex
  rw [E]
  congr 1
  apply congrArg (actualAllGenusInsertedIndex g n Bn ny B H)
  funext o
  have Q:((-1:ℂ)^N*actualNormalizedRelativeDet a o=(-1:ℂ)^N*ρ)↔actualNormalizedRelativeDet a o=ρ:=
    ⟨mul_left_cancel₀ (pow_ne_zero N (neg_ne_zero.mpr one_ne_zero)),congrArg (fun z:ℂ=>(-1:ℂ)^N*z)⟩
  simp only [Q]

theorem actual_half_turn_det_moment_covariance(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a:ℂ)(m:ℕ):
    actualDeterminantMoment (N:=N) (k:=k) (τ:=halfTurnHolonomy k τ)
      g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn) (half_turn_flavor_reflection_nonzero ny)
      (half_turn_flavor_reflection_balanced B) (halfTurnHalfLiftReflection H) a m=
    ((-1:ℂ)^(N*m)*halfTurnGeneralFluxPhase N n)*
      actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m:=by
  have E:=actual_half_turn_det_inserted_transport ny B L nc nt C g n Bn a (fun D=>D^m) (N:=N)
  unfold actualDeterminantMoment
  rw [E]
  unfold actualAllGenusInsertedIndex
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro o _
  simp only [mul_pow,←pow_mul]
  ring

#print axioms actual_half_turn_det_sector_covariance
#print axioms actual_half_turn_det_moment_covariance
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
