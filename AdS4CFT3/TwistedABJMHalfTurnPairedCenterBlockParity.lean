import AdS4CFT3.TwistedABJMHalfTurnPairedInversionAllGenusWeights
import AdS4CFT3.TwistedABJMActualAllGenusAbsolutePressureGap
import AdS4CFT3.TwistedABJMActualCenterReducedWeightedReality
/-! # Paired-flavor signed partners survive true center reduction

The permutation T conjugates the center phase d to d⁻¹
and T² acts by the common center -1. Thus the actual
center-reduced regular active spectrum carries an involution,
not just an assumed pairing of saddle labels. The two blocks
have equal cardinalities even for nontrivial stabilizers.
For odd rank and even genus the actual nonzero orbital terms
are opposite, ruling out EVERY fixed active center block;
their exact stabilizer-weighted contributions cancel in pairs.
This is stronger than vanishing of the ungrouped sum. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ c a b p q:ℂ}

theorem half_turn_paired_center_inverse (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    (d:rootsOfUnity k ℂ)(o:Quotient (activeWeylSetoid N k τ (halfTurnFlavor a b))):
    halfTurnPairedInversionOrbit ha hb nc nt C Ek (d•o)=
      d⁻¹•halfTurnPairedInversionOrbit ha hb nc nt C Ek o:=by
  refine Quotient.inductionOn o ?_
  intro z
  change Quotient.mk _ (halfTurnPairedInversionActiveRoot ha hb nc nt C Ek
      (actualCenterActiveRoot (Units.ne_zero d.val) (actual_center_root_phase d) z))=
    Quotient.mk _ (actualCenterActiveRoot (Units.ne_zero (d⁻¹).val) (actual_center_root_phase d⁻¹)
      (halfTurnPairedInversionActiveRoot ha hb nc nt C Ek z))
  apply congrArg (Quotient.mk (activeWeylSetoid N k τ (halfTurnFlavor a b)))
  apply Subtype.ext
  funext i
  cases i with
  | inl i =>
    change c/((d.val:ℂ)*upperTuple z.val i)=((d⁻¹).val:ℂ)*(c/upperTuple z.val i)
    rw [Subgroup.coe_inv,Units.val_inv_eq_inv_val]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  | inr j =>
    change -c/((d.val:ℂ)*lowerTuple z.val j)=((d⁻¹).val:ℂ)*(-c/lowerTuple z.val j)
    rw [Subgroup.coe_inv,Units.val_inv_eq_inv_val]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

def halfTurnPairedCenterReduced(ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k):
    ActualCenterReducedSpectrum N k τ (halfTurnFlavor a b)→ActualCenterReducedSpectrum N k τ (halfTurnFlavor a b):=
  Quotient.map (halfTurnPairedInversionOrbit ha hb nc nt C Ek) (by
    intro x y E
    obtain ⟨d,D⟩:=MulAction.mem_orbit_iff.mp E
    rw [←D,half_turn_paired_center_inverse ha hb nc nt C Ek]
    exact MulAction.mem_orbit _ _)

theorem half_turn_paired_center_reduced_involutive (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k):
    Function.Involutive (halfTurnPairedCenterReduced (N:=N) ha hb nc nt C Ek):=by
  intro q
  refine Quotient.inductionOn q ?_
  intro o
  change Quotient.mk _ (halfTurnPairedInversionOrbit ha hb nc nt C Ek
    (halfTurnPairedInversionOrbit ha hb nc nt C Ek o))=Quotient.mk _ o
  rw [half_turn_paired_inversion_orbit_square ha hb nc nt C Ek o]
  apply Quotient.sound
  let d:rootsOfUnity k ℂ:=⟨Units.mk0 (-1) (neg_ne_zero.mpr one_ne_zero),Units.ext (by
    change (-1:ℂ)^k=1
    rw [Ek.neg_pow,one_pow])⟩
  exact ⟨d,rfl⟩

def halfTurnPairedCenterBlockEquiv(ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    (o:Quotient (activeWeylSetoid N k τ (halfTurnFlavor a b))):
    MulAction.orbit (rootsOfUnity k ℂ) o≃
      MulAction.orbit (rootsOfUnity k ℂ) (halfTurnPairedInversionOrbit ha hb nc nt C Ek o) := by
  let e:=halfTurnPairedInversionOrbitPerm (N:=N) ha hb nc nt C Ek
  refine
    { toFun:=fun x=>⟨e x.val,?_⟩
      invFun:=fun y=>⟨e.symm y.val,?_⟩
      left_inv:=fun x=>Subtype.ext (e.symm_apply_apply x.val)
      right_inv:=fun y=>Subtype.ext (e.apply_symm_apply y.val) }
  · obtain ⟨d,D⟩:=MulAction.mem_orbit_iff.mp x.property
    change halfTurnPairedInversionOrbit ha hb nc nt C Ek x.val∈_
    rw [←D,half_turn_paired_center_inverse ha hb nc nt C Ek]
    exact MulAction.mem_orbit _ _
  · obtain ⟨d,D⟩:=MulAction.mem_orbit_iff.mp y.property
    have E:e (d⁻¹•o)=y.val:=by
      change halfTurnPairedInversionOrbit ha hb nc nt C Ek (d⁻¹•o)=_
      rw [half_turn_paired_center_inverse ha hb nc nt C Ek,inv_inv,D]
    have Q:e.symm y.val=d⁻¹•o:=by rw [←E,e.symm_apply_apply]
    rw [Q]
    exact MulAction.mem_orbit _ _

theorem half_turn_paired_center_multiplicity(ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    (z:ActualCenterReducedSpectrum N k τ (halfTurnFlavor a b)):
    actualCenterReducedMultiplicity (halfTurnPairedCenterReduced ha hb nc nt C Ek z)=actualCenterReducedMultiplicity z:=by
  refine Quotient.inductionOn z ?_
  intro o
  exact (Nat.card_congr (halfTurnPairedCenterBlockEquiv ha hb nc nt C Ek o)).symm

theorem half_turn_paired_center_weight_parity(np:p≠0)(nq:q≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1)
    (z:ActualCenterReducedSpectrum N k τ (halfTurnFlavor (p^2) (q^2))):
    let ny:=half_turn_flavor_nonzero (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    let B:=half_turn_flavor_balanced (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    let H:=halfTurnPhysicalHalfLift p q
    actualCenterReducedWeight g n Bn ny B H
      (halfTurnPairedCenterReduced (pow_ne_zero 2 np) (pow_ne_zero 2 nq) nc nt C Ek z)=
      halfTurnPairedParity N g*actualCenterReducedWeight g n Bn ny B H z:=by
  dsimp only
  refine Quotient.inductionOn z ?_
  intro o
  exact half_turn_paired_inversion_orbital_weight np nq nc nt C Ek g n Bn E2 E3 o

theorem half_turn_paired_center_weighted_parity(np:p≠0)(nq:q≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1)
    (z:ActualCenterReducedSpectrum N k τ (halfTurnFlavor (p^2) (q^2))):
    let ny:=half_turn_flavor_nonzero (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    let B:=half_turn_flavor_balanced (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    let H:=halfTurnPhysicalHalfLift p q
    actualCenterReducedWeightedWeight g n Bn ny B H
      (halfTurnPairedCenterReduced (pow_ne_zero 2 np) (pow_ne_zero 2 nq) nc nt C Ek z)=
      halfTurnPairedParity N g*actualCenterReducedWeightedWeight g n Bn ny B H z:=by
  dsimp only
  unfold actualCenterReducedWeightedWeight
  rw [half_turn_paired_center_multiplicity,half_turn_paired_center_weight_parity np nq nc nt C Ek g n Bn E2 E3]
  ring

theorem half_turn_odd_rank_even_genus_no_fixed_active_center_block
    (np:p≠0)(nq:q≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)(ON:Odd N)
    (g:ℕ)(Eg:Even g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1)
    (z:ActualCenterReducedSpectrum N k τ (halfTurnFlavor (p^2) (q^2))):
    halfTurnPairedCenterReduced (pow_ne_zero 2 np) (pow_ne_zero 2 nq) nc nt C Ek z≠z:=by
  intro E
  let ny:=half_turn_flavor_nonzero (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
  let B:=half_turn_flavor_balanced (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
  let H:=halfTurnPhysicalHalfLift p q
  have W:=half_turn_paired_center_weight_parity np nq nc nt C Ek g n Bn E2 E3 z
  dsimp only at W
  rw [E,half_turn_paired_parity_odd_rank_even_genus ON Eg,neg_one_mul] at W
  have Z:actualCenterReducedWeight g n Bn ny B H z=0:=by linear_combination W/2
  revert Z
  refine Quotient.inductionOn z ?_
  intro o Z
  exact original_active_all_genus_orbital_weight_nonzero ny B (half_turn_paired_physical_lift np nq) g n Bn o Z

/-- No genus or flux assumption is actually needed for the
freeness of the center-reduced pairing at odd rank. -/
theorem half_turn_odd_rank_no_fixed_center_block
    (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)(ON:Odd N)
    (z:ActualCenterReducedSpectrum N k τ (halfTurnFlavor a b)):
    halfTurnPairedCenterReduced ha hb nc nt C Ek z≠z:=by
  refine Quotient.inductionOn z ?_
  intro o E
  let T:=halfTurnPairedInversionOrbit (N:=N) ha hb nc nt C Ek
  have F:T o∈MulAction.orbit (rootsOfUnity k ℂ) o:=Quotient.exact E
  obtain ⟨d,D⟩:=MulAction.mem_orbit_iff.mp F
  have S:T (T o)=o:=by
    calc
      _=T (d•o):=congrArg T D.symm
      _=d⁻¹•T o:=half_turn_paired_center_inverse ha hb nc nt C Ek d o
      _=o:=by rw [←D,←mul_smul,inv_mul_cancel,one_smul]
  unfold T at S
  rw [half_turn_paired_inversion_orbit_square ha hb nc nt C Ek o] at S
  have R:=actual_center_fixed_has_rank_root (neg_ne_zero.mpr (one_ne_zero: (1:ℂ)≠0))
    (by rw [Ek.neg_pow,one_pow]) o S
  rw [ON.neg_one_pow] at R
  norm_num at R

#print axioms half_turn_odd_rank_no_fixed_center_block
#print axioms half_turn_paired_center_reduced_involutive
#print axioms half_turn_paired_center_weighted_parity
#print axioms half_turn_odd_rank_even_genus_no_fixed_active_center_block
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
