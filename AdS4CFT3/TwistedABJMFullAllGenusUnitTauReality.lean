import AdS4CFT3.TwistedABJMPhysicalAntiunitaryRamondWeight
/-! # Reality of the complete actual signed all-genus index at unit τ

For every positive Chern-Simons level and unit-modulus
relative topological fugacity, the compensated antiunitary
exchange is an involution of the entire actual regular
active Weyl-orbit spectrum. Every weight at arbitrary
genus and physical balanced integral twist is conjugated
without residual phase. Summing over this permutation
therefore proves the reality of the true complete active
index, including all competing regular Bethe solutions,
not only a chosen logarithmic or cyclic sector.

Reality does not imply positivity or large-N dominance;
the exact complex signed cancellation deficit remains. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ ell:ℂ}{Y H:Flavors}

def compensatedAntiActiveRoot (T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(z:ActiveOriginalPoint N k τ Y):ActiveOriginalPoint N k τ Y:=
  ⟨compensatedAntiPoint ell z.val,compensated_anti_preserves_active T nell L U B z.property⟩

theorem compensated_anti_preserves_weyl(ell:ℂ){z w:CoeffPoint N}(E:WeylEquivalent z w):
    WeylEquivalent (compensatedAntiPoint ell z) (compensatedAntiPoint ell w):=by
  obtain ⟨ex,ey,X,Z⟩:=E
  refine ⟨ey,ex,?_,?_⟩
  · funext i
    rw [compensated_anti_lower,Function.comp_apply,compensated_anti_lower,Z,Function.comp_apply]
  · funext j
    rw [compensated_anti_upper,Function.comp_apply,compensated_anti_upper,X,Function.comp_apply]

def compensatedAntiOrbit(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)(U:∀a,‖Y a‖=1)(B:balanced Y):
    Quotient (activeWeylSetoid N k τ Y)→Quotient (activeWeylSetoid N k τ Y):=
  Quotient.map (compensatedAntiActiveRoot T nell L U B) (fun z w E=>
    (activeWeylSetoid_is_original_permutation _ _).mpr
      (compensated_anti_preserves_weyl ell ((activeWeylSetoid_is_original_permutation z w).mp E)))

theorem compensated_anti_orbit_involutive(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (Uell:‖ell‖=1)(U:∀a,‖Y a‖=1)(B:balanced Y):
    Function.Involutive (compensatedAntiOrbit (N:=N) T nell L U B):=by
  intro o
  refine Quotient.inductionOn o ?_
  intro z
  change Quotient.mk _ (compensatedAntiActiveRoot T nell L U B (compensatedAntiActiveRoot T nell L U B z))=
    Quotient.mk _ z
  have E:compensatedAntiActiveRoot T nell L U B (compensatedAntiActiveRoot T nell L U B z)=z:=
    Subtype.ext (compensated_anti_involutive Uell z.val)
  rw [E]

theorem compensated_anti_orbital_weight(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(o:Quotient (activeWeylSetoid N k τ Y)):
    physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H (compensatedAntiOrbit T nell L U B o)=
    conj (physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o):=by
  refine Quotient.inductionOn o ?_
  intro z
  change rootRepresentativeWeight g n k τ Y H (compensatedAntiPoint ell z.val)=
    conj (rootRepresentativeWeight g n k τ Y H z.val)
  exact compensated_anti_rootRepresentativeWeight T nell L U B HL g n Bn z.val z.property.1.2.2.1 z.property.1.2.2.2

theorem complete_original_all_genus_index_conj_eq(hk:0<k)(T:‖τ‖=1)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    conj (originalActiveAllGenusIndex g n Bn N k τ (unit_chemical_ne_zero U) B H)=
      originalActiveAllGenusIndex g n Bn N k τ (unit_chemical_ne_zero U) B H:=by
  obtain ⟨ell,L,Uell⟩:=unit_tau_compensation_exists hk T
  have nell:ell≠0:=by intro E;rw [E,norm_zero] at Uell;exact zero_ne_one Uell
  let ny:=unit_chemical_ne_zero U
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let e:Equiv.Perm (Quotient (activeWeylSetoid N k τ Y)):=
    Function.Involutive.toPerm _ (compensated_anti_orbit_involutive T nell L Uell U B)
  unfold originalActiveAllGenusIndex
  rw [map_sum]
  calc
    _=∑o:Quotient (activeWeylSetoid N k τ Y),physicalWeylOrbitalWeight g n Bn ny B H (e o):=by
      apply sum_congr rfl
      intro o _
      exact (compensated_anti_orbital_weight T nell L U B HL g n Bn o).symm
    _=_:=Equiv.sum_comp e (physicalWeylOrbitalWeight g n Bn ny B H)

theorem complete_original_all_genus_index_real(hk:0<k)(T:‖τ‖=1)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    (originalActiveAllGenusIndex g n Bn N k τ (unit_chemical_ne_zero U) B H).im=0:=by
  have E:=congrArg Complex.im (complete_original_all_genus_index_conj_eq (N:=N) hk T U B HL g n Bn)
  simp only [Complex.conj_im] at E
  linarith

#print axioms compensated_anti_orbital_weight
#print axioms complete_original_all_genus_index_conj_eq
#print axioms complete_original_all_genus_index_real
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
