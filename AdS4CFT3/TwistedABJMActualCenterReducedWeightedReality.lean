import AdS4CFT3.TwistedABJMActualCenterReducedAntiunitary
import AdS4CFT3.TwistedABJMActualCenterStabilizerWeightedSum
/-! # Correct stabilizer weights for the center-reduced antiunitary sum

For arbitrary N,k, every center block receives its exact
positive multiplicity, not a universal factor k.
Compensated antiunitarity bijects a center block with its
anti partner by inversion of the center phase, so the
multiplicities are preserved even at nontrivial stabilizer.
Thus the *weighted* block term is conjugated exactly,
and a fixed block has a positive weighted contribution
at even exponents. Genuine distinct anti partner blocks
contribute twice the real part of one block weight. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ ell:ℂ}{Y H:Flavors}

def actualCenterReducedMultiplicity:ActualCenterReducedSpectrum N k τ Y→ℕ:=
  Quotient.lift (fun o=>Nat.card (MulAction.orbit (rootsOfUnity k ℂ) o)) (by
    intro p q E
    obtain ⟨a,A⟩:=MulAction.mem_orbit_iff.mp E
    rw [←A,MulAction.orbit_smul])

def actualCenterReducedWeightedWeight (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(q:ActualCenterReducedSpectrum N k τ Y):ℂ:=
  (actualCenterReducedMultiplicity q:ℂ)*actualCenterReducedWeight g n Bn ny B H q

theorem actual_center_reduced_full_weighted_sum
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):
    letI:Finite (Quotient (activeWeylSetoid N k τ Y)):=finite_original_active_Weyl_spectrum N k τ ny B
    letI:Fintype (ActualCenterReducedSpectrum N k τ Y):=Fintype.ofFinite _
    originalActiveAllGenusIndex g n Bn N k τ ny B H=
      ∑q:ActualCenterReducedSpectrum N k τ Y,actualCenterReducedWeightedWeight g n Bn ny B H q:=by
  letI:Finite (Quotient (activeWeylSetoid N k τ Y)):=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype (ActualCenterReducedSpectrum N k τ Y):=Fintype.ofFinite _
  rw [actual_center_full_signed_index_weighted]
  apply sum_congr rfl
  intro q _
  have E:(Quotient.mk _ q.out:ActualCenterReducedSpectrum N k τ Y)=q:=Quotient.out_eq' _
  calc
    _=actualCenterReducedWeightedWeight g n Bn ny B H (Quotient.mk _ q.out):=rfl
    _=_:=congrArg (actualCenterReducedWeightedWeight g n Bn ny B H) E

def actualAntiCenterBlockEquiv(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (Uell:‖ell‖=1)(U:∀a,‖Y a‖=1)(B:balanced Y)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    MulAction.orbit (rootsOfUnity k ℂ) o≃
      MulAction.orbit (rootsOfUnity k ℂ) (compensatedAntiOrbit T nell L U B o) where
  toFun p:=⟨compensatedAntiOrbit T nell L U B p.val,by
    obtain ⟨a,A⟩:=MulAction.mem_orbit_iff.mp p.property
    rw [←A,actual_anti_center_group_inverse hk]
    exact MulAction.mem_orbit _ _⟩
  invFun p:=⟨compensatedAntiOrbit T nell L U B p.val,by
    obtain ⟨a,A⟩:=MulAction.mem_orbit_iff.mp p.property
    rw [←A,actual_anti_center_group_inverse hk,compensated_anti_orbit_involutive T nell L Uell U B o]
    exact MulAction.mem_orbit _ _⟩
  left_inv p:=Subtype.ext (compensated_anti_orbit_involutive T nell L Uell U B p.val)
  right_inv p:=Subtype.ext (compensated_anti_orbit_involutive T nell L Uell U B p.val)

theorem actual_center_reduced_anti_multiplicity(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (Uell:‖ell‖=1)(U:∀a,‖Y a‖=1)(B:balanced Y)(q:ActualCenterReducedSpectrum N k τ Y):
    actualCenterReducedMultiplicity (actualCenterReducedAnti hk T nell L U B q)=actualCenterReducedMultiplicity q:=by
  refine Quotient.inductionOn q ?_
  intro o
  exact (Nat.card_congr (actualAntiCenterBlockEquiv hk T nell L Uell U B o)).symm

theorem actual_center_reduced_weighted_anti_conjugates(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (Uell:‖ell‖=1)(U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(q:ActualCenterReducedSpectrum N k τ Y):
    actualCenterReducedWeightedWeight g n Bn (unit_chemical_ne_zero U) B H (actualCenterReducedAnti hk T nell L U B q)=
      conj (actualCenterReducedWeightedWeight g n Bn (unit_chemical_ne_zero U) B H q):=by
  unfold actualCenterReducedWeightedWeight
  rw [actual_center_reduced_anti_multiplicity hk T nell L Uell U B,
    actual_center_reduced_weight_conjugates hk T nell L U B HL g n Bn q,map_mul]
  simp

theorem actual_center_reduced_multiplicity_positive(ny:∀a,Y a≠0)(B:balanced Y)
    (q:ActualCenterReducedSpectrum N k τ Y):0<actualCenterReducedMultiplicity q:=by
  refine Quotient.inductionOn q ?_
  intro o
  letI:Finite (Quotient (activeWeylSetoid N k τ Y)):=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Nonempty (MulAction.orbit (rootsOfUnity k ℂ) o):=⟨⟨o,MulAction.mem_orbit_self o⟩⟩
  exact Nat.card_pos

theorem actual_center_reduced_fixed_weighted_even_positive(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (t m1 m2 m3:ℤ)(G:(g:ℤ)-1=2*t)(E1:n 1=2*m1)(E2:n 2=2*m2)(E3:n 3=2*m3)
    (q:ActualCenterReducedSpectrum N k τ Y)(F:actualCenterReducedAnti hk T nell L U B q=q):
    ∃a:ℝ,0<a∧actualCenterReducedWeightedWeight g n Bn (unit_chemical_ne_zero U) B H q=(a:ℂ):=by
  revert F
  refine Quotient.inductionOn q ?_
  intro o F
  have E:actualAntiCenterFixed T nell L U B o:=(actual_anti_center_fixed_iff_reduced_fixed hk T nell L U B o).mpr F
  obtain ⟨a,pa,A⟩:=actual_anti_center_fixed_even_exponents_positive T nell L U B HL g n Bn t m1 m2 m3 G E1 E2 E3 o E
  let d:=actualCenterReducedMultiplicity (Quotient.mk _ o)
  have dp:0<(d:ℝ):=by exact_mod_cast actual_center_reduced_multiplicity_positive (unit_chemical_ne_zero U) B (Quotient.mk _ o)
  refine ⟨(d:ℝ)*a,mul_pos dp pa,?_⟩
  change (d:ℂ)*physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o=_
  rw [A,Complex.ofReal_mul]
  push_cast
  rfl

theorem actual_center_reduced_distinct_partner_pair_term(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (Uell:‖ell‖=1)(U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(q:ActualCenterReducedSpectrum N k τ Y):
    let W:=actualCenterReducedWeightedWeight g n Bn (unit_chemical_ne_zero U) B H
    W q+W (actualCenterReducedAnti hk T nell L U B q)=((2*(W q).re:ℝ):ℂ):=by
  dsimp only
  rw [actual_center_reduced_weighted_anti_conjugates hk T nell L Uell U B HL g n Bn q]
  apply Complex.ext <;>simp [two_mul]

#print axioms actual_center_reduced_full_weighted_sum
#print axioms actual_center_reduced_weighted_anti_conjugates
#print axioms actual_center_reduced_fixed_weighted_even_positive
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
