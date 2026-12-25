import AdS4CFT3.TwistedABJMActualAllGenusCenterAction
/-! # Actual integer-twist center invariance, not just squared handle

A common square root μ of the center phase c transports
the actual Cartan lifts of both nodes. Every Ramond
half-ratio cancels μ even before exponentiation. Thus
the true unsquared all-genus term is unchanged, after
using already checked independence of the Cartan lifts.
Any physical anti-conjugation orbit which is center
equivalent to itself has real reference handle and
primitive magnetic characters, hence positive even-power
weights. This does not imply the same for a genuinely
distinct anti partner of a center orbit. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ c ell:ℂ}{Y H:Flavors}

theorem actual_center_halfRatio {μ p q:ℂ}(nm:μ≠0)(H:Flavors)(a:Fin 4):
    physicalHalfRatio H (μ*p) (μ*q) a=physicalHalfRatio H p q a:=by
  unfold physicalHalfRatio
  split_ifs <;>rw [mul_div_mul_left _ _ nm]

theorem actual_center_liftedMatterProducts {μ:ℂ}(nm:μ≠0)(H:Flavors)(p q:Fin N→ℂ)(a:Fin 4):
    liftedMatterProducts H (fun i=>μ*p i) (fun j=>μ*q j) a=liftedMatterProducts H p q a:=by
  unfold liftedMatterProducts liftedRamond
  simp_rw [actual_center_halfRatio nm]

theorem actual_center_allGenusLiftedTerm (nc:c≠0)(C:c^k=1){μ:ℂ}(nm:μ≠0)
    (g:ℕ)(n:Fin 4→ℤ)(z:CoeffPoint N)(p q:Fin N→ℂ)
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    actualAllGenusLiftedTerm g n k τ Y H (actualCenterPoint c z) (fun i=>μ*p i) (fun j=>μ*q j)=
      actualAllGenusLiftedTerm g n k τ Y H z p q:=by
  unfold actualAllGenusLiftedTerm
  rw [actual_center_physicalGaugeFactor nc C z S]
  simp_rw [actual_center_liftedMatterProducts nm]

theorem actual_center_rootRepresentativeWeight (nc:c≠0)(C:c^k=1)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    rootRepresentativeWeight g n k τ Y H (actualCenterPoint c z)=rootRepresentativeWeight g n k τ Y H z:=by
  obtain ⟨μ,M⟩:=exists_complex_square_root c
  have nm:μ≠0:=fun E=>nc (by rw [←M,E,zero_pow (by decide)])
  let p:=chosenLowerGaugeLift z
  let q:=chosenUpperGaugeLift z
  let p':Fin N→ℂ:=fun i=>μ*p i
  let q':Fin N→ℂ:=fun j=>μ*q j
  let w:=actualCenterPoint c z
  have P:∀i,p' i^2=lowerTuple w i:=by
    intro i
    change (μ*p i)^2=c*lowerTuple z i
    rw [mul_pow,M,chosenLowerGaugeLift_square]
  have Q:∀j,q' j^2=upperTuple w j:=by
    intro j
    change (μ*q j)^2=c*upperTuple z j
    rw [mul_pow,M,chosenUpperGaugeLift_square]
  have R':=actual_center_regular nc z R
  have np':∀i,p' i≠0:=fun i E=>R'.1 i (by rw [←P i,E,zero_pow (by decide)])
  have nq':∀j,q' j≠0:=fun j E=>R'.2.1 j (by rw [←Q j,E,zero_pow (by decide)])
  have E:=actual_all_genus_independent_gauge_lifts g n Bn k τ Y H w p' (chosenLowerGaugeLift w) q'
    (chosenUpperGaugeLift w) (fun i=>(chosenLowerGaugeLift_square w i).trans (P i).symm)
    (fun j=>(chosenUpperGaugeLift_square w j).trans (Q j).symm) np' nq'
  change actualAllGenusLiftedTerm g n k τ Y H w (chosenLowerGaugeLift w) (chosenUpperGaugeLift w)=_
  rw [E]
  exact actual_center_allGenusLiftedTerm nc C nm g n z p q S

theorem actual_center_orbital_weight(nc:c≠0)(C:c^k=1)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(ny:∀a,Y a≠0)(B:balanced Y)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    physicalWeylOrbitalWeight g n Bn ny B H (actualCenterOrbit nc C o)=
      physicalWeylOrbitalWeight g n Bn ny B H o:=by
  refine Quotient.inductionOn o ?_
  intro z
  change rootRepresentativeWeight g n k τ Y H (actualCenterPoint c z.val)=rootRepresentativeWeight g n k τ Y H z.val
  exact actual_center_rootRepresentativeWeight nc C g n Bn z.val z.property.1.2.2.1 z.property.1.2.2.2

def actualAntiCenterFixed (T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)(U:∀a,‖Y a‖=1)(B:balanced Y)
    (o:Quotient (activeWeylSetoid N k τ Y)):Prop:=
  ∃c:ℂ,∃nc:c≠0,∃C:c^k=1,compensatedAntiOrbit T nell L U B o=actualCenterOrbit nc C o

theorem actual_anti_center_fixed_orbital_weight_real
    (T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)(U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (o:Quotient (activeWeylSetoid N k τ Y))(F:actualAntiCenterFixed T nell L U B o):
    conj (physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o)=
      physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o:=by
  obtain ⟨c,nc,C,E⟩:=F
  rw [←compensated_anti_orbital_weight T nell L U B HL g n Bn o,E,
    actual_center_orbital_weight nc C]

theorem actual_anti_center_fixed_reference_and_magnetic_real
    (T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)(U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (o:Quotient (activeWeylSetoid N k τ Y))(F:actualAntiCenterFixed T nell L U B o):
    let q:=actualActiveWeylQuotientEquiv (unit_chemical_ne_zero U) B o
    conj (quotientReferenceHandle (unit_chemical_ne_zero U) B H q)=quotientReferenceHandle (unit_chemical_ne_zero U) B H q∧
      ∀i:Fin 3,conj (quotientMagneticCharacter (unit_chemical_ne_zero U) B H i q)=
        quotientMagneticCharacter (unit_chemical_ne_zero U) B H i q:=by
  dsimp only
  constructor
  · unfold quotientReferenceHandle
    rw [←physicalWeylOrbitalWeight_eq_quotient 2 referenceGenusTwoTwist reference_genus_two_twist_balanced]
    exact actual_anti_center_fixed_orbital_weight_real T nell L U B HL _ _ _ o F
  · intro i
    unfold quotientMagneticCharacter
    rw [←physicalWeylOrbitalWeight_eq_quotient 1 (primitiveMagneticTwist i) (primitive_magnetic_twist_balanced i)]
    exact actual_anti_center_fixed_orbital_weight_real T nell L U B HL _ _ _ o F

theorem actual_anti_center_fixed_even_exponents_positive
    (T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)(U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (t m1 m2 m3:ℤ)(G:(g:ℤ)-1=2*t)(E1:n 1=2*m1)(E2:n 2=2*m2)(E3:n 3=2*m3)
    (o:Quotient (activeWeylSetoid N k τ Y))(F:actualAntiCenterFixed T nell L U B o):
    ∃r:ℝ,0<r∧physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o=(r:ℂ):=by
  let ny:=unit_chemical_ne_zero U
  let q:=actualActiveWeylQuotientEquiv ny B o
  obtain ⟨K,V⟩:=actual_anti_center_fixed_reference_and_magnetic_real T nell L U B HL o F
  obtain ⟨a,pa,A⟩:=real_nonzero_even_zpow_positive K (quotient_reference_handle_nonzero ny B HL q) t
  obtain ⟨b,pb,B1⟩:=real_nonzero_even_zpow_positive (V 0) (quotient_magnetic_character_nonzero ny B HL 0 q) m1
  obtain ⟨d,pd,D⟩:=real_nonzero_even_zpow_positive (V 1) (quotient_magnetic_character_nonzero ny B HL 1 q) m2
  obtain ⟨e,pe,E⟩:=real_nonzero_even_zpow_positive (V 2) (quotient_magnetic_character_nonzero ny B HL 2 q) m3
  refine ⟨a*b*d*e,mul_pos (mul_pos (mul_pos pa pb) pd) pe,?_⟩
  rw [physicalWeylOrbitalWeight_eq_quotient g n Bn ny B H o,
    actual_quotient_flux_genus_factorization ny B HL g n Bn,G,E1,E2,E3]
  change (quotientReferenceHandle ny B H q)^(2*t)*(quotientMagneticCharacter ny B H 0 q)^(2*m1)*
    (quotientMagneticCharacter ny B H 1 q)^(2*m2)*(quotientMagneticCharacter ny B H 2 q)^(2*m3)=_
  rw [A,B1,D,E];push_cast;rfl

#print axioms actual_center_orbital_weight
#print axioms actual_anti_center_fixed_even_exponents_positive
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
