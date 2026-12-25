import AdS4CFT3.TwistedABJMActualAllGenusCenterBlocks
/-! # Physical antiunitary action after identifying actual center copies

Conjugation of a common center phase sends it to its inverse.
The compensated node exchange consequently descends to the
center-reduced physical Bethe spectrum, and this descended
action is independent of the choice of k-th-root compensation.
A fixed center block is precisely an original active orbit
whose anti partner differs only by a common center phase.
All such blocks have real weights, positive for even genus
and independent flux exponents. This eliminates artificial
negative-phase competition between center copies; distinct
nonfixed blocks are genuine potential competitors. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ ell:ℂ}{Y H:Flavors}

abbrev ActualCenterReducedSpectrum(N k:ℕ)(τ:ℂ)(Y:Flavors):=
  MulAction.orbitRel.Quotient (rootsOfUnity k ℂ) (Quotient (activeWeylSetoid N k τ Y))

theorem actual_center_root_norm_one(hk:0<k)(a:rootsOfUnity k ℂ):‖(a.val:ℂ)‖=1:=by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').mp
  rw [←norm_pow,actual_center_root_phase,norm_one]

theorem actual_anti_center_group_inverse(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(a:rootsOfUnity k ℂ)(o:Quotient (activeWeylSetoid N k τ Y)):
    compensatedAntiOrbit T nell L U B (a•o)=a⁻¹•compensatedAntiOrbit T nell L U B o:=by
  have E:conj (a.val:ℂ)=((a⁻¹).val:ℂ):=by
    rw [Subgroup.coe_inv,Units.val_inv_eq_inv_val]
    exact (Complex.inv_eq_conj (actual_center_root_norm_one hk a)).symm
  refine Quotient.inductionOn o ?_
  intro z
  change Quotient.mk _ (compensatedAntiActiveRoot T nell L U B (actualCenterActiveRoot (Units.ne_zero a.val) (actual_center_root_phase a) z))=
    Quotient.mk _ (actualCenterActiveRoot (Units.ne_zero (a⁻¹).val) (actual_center_root_phase a⁻¹) (compensatedAntiActiveRoot T nell L U B z))
  apply congrArg (Quotient.mk (activeWeylSetoid N k τ Y))
  apply Subtype.ext
  funext i
  cases i with
  | inl i =>
    change ell*conj ((a.val:ℂ)*upperTuple z.val i)=((a⁻¹).val:ℂ)*(ell*conj (upperTuple z.val i))
    rw [map_mul,E];ring
  | inr j =>
    change ell*conj ((a.val:ℂ)*lowerTuple z.val j)=((a⁻¹).val:ℂ)*(ell*conj (lowerTuple z.val j))
    rw [map_mul,E];ring

def actualCenterReducedAnti(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y):ActualCenterReducedSpectrum N k τ Y→ActualCenterReducedSpectrum N k τ Y:=
  Quotient.map (compensatedAntiOrbit T nell L U B) (by
    intro p q E
    obtain ⟨a,A⟩:=MulAction.mem_orbit_iff.mp E
    rw [←A,actual_anti_center_group_inverse hk]
    exact MulAction.mem_orbit _ _)

theorem actual_center_reduced_anti_involutive(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (Uell:‖ell‖=1)(U:∀a,‖Y a‖=1)(B:balanced Y):
    Function.Involutive (actualCenterReducedAnti (N:=N) hk T nell L U B):=by
  intro q
  refine Quotient.inductionOn q ?_
  intro o
  change Quotient.mk _ (compensatedAntiOrbit T nell L U B (compensatedAntiOrbit T nell L U B o))=Quotient.mk _ o
  rw [compensated_anti_orbit_involutive T nell L Uell U B o]

theorem actual_anti_center_fixed_iff_reduced_fixed(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualAntiCenterFixed T nell L U B o↔
      actualCenterReducedAnti hk T nell L U B (Quotient.mk _ o)=
        (Quotient.mk _ o:ActualCenterReducedSpectrum N k τ Y):=by
  constructor
  · rintro ⟨c,nc,C,F⟩
    let a:rootsOfUnity k ℂ:=⟨Units.mk0 c nc,Units.ext (by simpa using C)⟩
    apply Quotient.sound
    change compensatedAntiOrbit T nell L U B o ∈ MulAction.orbit (rootsOfUnity k ℂ) o
    exact ⟨a,F.symm⟩
  · intro F
    have E:compensatedAntiOrbit T nell L U B o ∈ MulAction.orbit (rootsOfUnity k ℂ) o:=Quotient.exact F
    obtain ⟨a,A⟩:=MulAction.mem_orbit_iff.mp E
    exact ⟨a.val,Units.ne_zero _,actual_center_root_phase a,A.symm⟩

theorem actual_anti_change_compensation {ell':ℂ}(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (nell':ell'≠0)(L':ell'^k=conj τ)(U:∀a,‖Y a‖=1)(B:balanced Y)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    compensatedAntiOrbit T nell' L' U B o=
      actualCenterOrbit (div_ne_zero nell' nell)
        (show (ell'/ell)^k=1 by rw [div_pow,L,L',div_self (by rw [←L];exact pow_ne_zero _ nell)]) (compensatedAntiOrbit T nell L U B o):=by
  refine Quotient.inductionOn o ?_
  intro z
  change Quotient.mk _ (compensatedAntiActiveRoot T nell' L' U B z)=
    Quotient.mk _ (actualCenterActiveRoot _ _ (compensatedAntiActiveRoot T nell L U B z))
  apply congrArg (Quotient.mk (activeWeylSetoid N k τ Y))
  apply Subtype.ext
  have E:ell'/ell*ell=ell':=div_mul_cancel₀ _ nell
  funext i
  cases i with
  | inl i =>
    change ell'*conj (upperTuple z.val i)=ell'/ell*(ell*conj (upperTuple z.val i))
    rw [←mul_assoc,E]
  | inr j =>
    change ell'*conj (lowerTuple z.val j)=ell'/ell*(ell*conj (lowerTuple z.val j))
    rw [←mul_assoc,E]

theorem actual_center_reduced_anti_compensation_independent(hk:0<k)
    {ell':ℂ}(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (nell':ell'≠0)(L':ell'^k=conj τ)(U:∀a,‖Y a‖=1)(B:balanced Y):
    actualCenterReducedAnti (N:=N) hk T nell L U B=actualCenterReducedAnti hk T nell' L' U B:=by
  funext q
  refine Quotient.inductionOn q ?_
  intro o
  change Quotient.mk _ (compensatedAntiOrbit T nell L U B o)=Quotient.mk _ (compensatedAntiOrbit T nell' L' U B o)
  symm
  apply Quotient.sound
  have E:=actual_anti_change_compensation T nell L nell' L' U B o
  let c:=ell'/ell
  have nc:c≠0:=div_ne_zero nell' nell
  have C:c^k=1:=by unfold c;rw [div_pow,L,L',div_self (by rw [←L];exact pow_ne_zero _ nell)]
  let a:rootsOfUnity k ℂ:=⟨Units.mk0 c nc,Units.ext (by simpa using C)⟩
  exact ⟨a,E.symm⟩

def actualCenterReducedWeight (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):ActualCenterReducedSpectrum N k τ Y→ℂ:=
  Quotient.lift (physicalWeylOrbitalWeight g n Bn ny B H) (by
    intro p q E
    obtain ⟨a,A⟩:=MulAction.mem_orbit_iff.mp E
    rw [←A]
    exact actual_center_orbital_weight (Units.ne_zero a.val) (actual_center_root_phase a) g n Bn ny B q)

theorem actual_center_reduced_weight_conjugates(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(q:ActualCenterReducedSpectrum N k τ Y):
    actualCenterReducedWeight g n Bn (unit_chemical_ne_zero U) B H (actualCenterReducedAnti hk T nell L U B q)=
      conj (actualCenterReducedWeight g n Bn (unit_chemical_ne_zero U) B H q):=by
  refine Quotient.inductionOn q ?_
  intro o
  exact compensated_anti_orbital_weight T nell L U B HL g n Bn o

#print axioms actual_anti_center_group_inverse
#print axioms actual_center_reduced_anti_compensation_independent
#print axioms actual_center_reduced_weight_conjugates
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
