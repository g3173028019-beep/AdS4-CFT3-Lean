import AdS4CFT3.TwistedABJMActualNaturalArcSectors

/-! # Exact signed physical arc indices and their remaining complement

The two coherent natural relative-phase arcs and the
complement form an exact partition of the original
finite active Weyl spectrum. Each partial signed
index is real at unit physical sources by the genuine
compensated antiunitary involution. The true reverse
source transformation exchanges the first two partial
indices, preserves the mixed/wall class, and retains
the exact Ramond flux sign. This does not assume that
the complementary class vanishes or is subleading.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualArcReverseLabel(j:Fin 3):Fin 3:=![1,0,2] j

theorem actual_arc_reverse_label_involutive:Function.Involutive actualArcReverseLabel:=by
  intro j;fin_cases j <;>rfl

theorem actual_reverse_coherent_sector(ny:∀a,Y a≠0){δ a b:ℝ}(A:a≤Real.pi/2)(B:b≤Real.pi/2)
    (i0:Fin N)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualNaturalArcSector (-δ) a b (reverseCoherentOrbitEquiv ny o)=
      actualArcReverseLabel (actualNaturalArcSector δ a b o):=by
  obtain ⟨F,G⟩:=actual_reverse_coherent_orbit_arcs (δ:=δ) ny A B o
  unfold actualNaturalArcSector
  by_cases P:actualForwardOrbitArc δ a b o
  · have Q:¬actualReverseOrbitArc δ a b o:=fun Q=>actual_arc_orbits_disjoint A B i0 o ⟨P,Q⟩
    simp only [P,if_true,Q,if_false,G.symm.not.mpr Q,F.mp P]
    rfl
  · by_cases Q:actualReverseOrbitArc δ a b o
    · simp only [P,if_false,Q,if_true,G.mp Q]
      rfl
    · simp only [P,if_false,Q,G.symm.not.mpr Q,F.symm.not.mpr P,if_false]
      rfl

def actualNaturalArcIndex(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(δ a b:ℝ)(j:Fin 3):ℂ:=
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  ∑o:Quotient (activeWeylSetoid N k τ Y),if actualNaturalArcSector δ a b o=j
    then physicalWeylOrbitalWeight g n Bn ny B H o else 0

theorem actual_full_index_arc_partition(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(B:balanced Y)(δ a b:ℝ):
    originalActiveAllGenusIndex g n Bn N k τ ny B H=
      ∑j:Fin 3,actualNaturalArcIndex g n Bn N k τ ny B H δ a b j:=by
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  unfold originalActiveAllGenusIndex actualNaturalArcIndex
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro o _
  simp [eq_comm]

theorem actual_natural_arc_index_conj_eq(hk:0<k)(T:‖τ‖=1)(U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(δ a b:ℝ)(j:Fin 3):
    conj (actualNaturalArcIndex g n Bn N k τ (unit_chemical_ne_zero U) B H δ a b j)=
      actualNaturalArcIndex g n Bn N k τ (unit_chemical_ne_zero U) B H δ a b j:=by
  obtain ⟨ell,L,Uell⟩:=unit_tau_compensation_exists hk T
  have ne:ell≠0:=by
    intro E
    rw [E,norm_zero] at Uell
    exact zero_ne_one Uell
  let ny:=unit_chemical_ne_zero U
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let e:Equiv.Perm X:=Function.Involutive.toPerm _
    (compensated_anti_orbit_involutive T ne L Uell U B)
  let f(o:X):ℂ:=if actualNaturalArcSector δ a b o=j then physicalWeylOrbitalWeight g n Bn ny B H o else 0
  unfold actualNaturalArcIndex
  change conj (∑o:X,f o)=∑o:X,f o
  rw [map_sum]
  calc
    _=∑o:X,f (e o):=by
      apply sum_congr rfl
      intro o _
      unfold f
      change conj (if actualNaturalArcSector δ a b o=j then _ else 0)=
        (if actualNaturalArcSector δ a b (compensatedAntiOrbit T ne L U B o)=j then _ else 0)
      rw [actual_anti_orbit_preserves_sector T ne L U B]
      split_ifs
      · exact (compensated_anti_orbital_weight T ne L U B HL g n Bn o).symm
      · exact map_zero _
    _=_:=Equiv.sum_comp e f

theorem actual_natural_arc_index_reverse_covariance(ny:∀a,Y a≠0)(B:balanced Y)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {δ a b:ℝ}(A:a≤Real.pi/2)(D:b≤Real.pi/2)(i0:Fin N)(j:Fin 3):
    actualNaturalArcIndex g n Bn N k (reverseCoherentTau k τ) (reverse_coherent_flavor_nonzero ny)
      (reverse_coherent_flavor_balanced B) (reverseCoherentHalfLift H) (-δ) a b (actualArcReverseLabel j)=
    reverseCoherentFluxSign N n*conj (actualNaturalArcIndex g n Bn N k τ ny B H δ a b j):=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let X':=Quotient (activeWeylSetoid N k (reverseCoherentTau k τ) (reverseCoherentFlavor Y))
  let ny':=reverse_coherent_flavor_nonzero ny
  let B':=reverse_coherent_flavor_balanced B
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  letI:Fintype X':=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k (reverseCoherentTau k τ) ny' B')
  let e:X≃X':=reverseCoherentOrbitEquiv ny
  let f(o:X):ℂ:=if actualNaturalArcSector δ a b o=j then physicalWeylOrbitalWeight g n Bn ny B H o else 0
  let F(o:X'):ℂ:=if actualNaturalArcSector (-δ) a b o=actualArcReverseLabel j then
    physicalWeylOrbitalWeight g n Bn ny' B' (reverseCoherentHalfLift H) o else 0
  unfold actualNaturalArcIndex
  change (∑o:X',F o)=reverseCoherentFluxSign N n*conj (∑o:X,f o)
  rw [map_sum,mul_sum]
  calc
    _=∑o:X,F (e o):=(Equiv.sum_comp e F).symm
    _=_:=by
      apply sum_congr rfl
      intro o _
      unfold f F
      rw [show actualNaturalArcSector (-δ) a b (e o)=actualArcReverseLabel (actualNaturalArcSector δ a b o)
        from actual_reverse_coherent_sector ny A D i0 o]
      have J:actualArcReverseLabel (actualNaturalArcSector δ a b o)=actualArcReverseLabel j↔
          actualNaturalArcSector δ a b o=j:=actual_arc_reverse_label_involutive.injective.eq_iff
      by_cases P:actualNaturalArcSector δ a b o=j
      · simp only [if_pos P,if_pos (J.mpr P)]
        exact reverse_coherent_orbit_weight ny B g n Bn o
      · simp only [if_neg P,if_neg (fun E=>P (J.mp E)),map_zero,mul_zero]

#print axioms actual_full_index_arc_partition
#print axioms actual_natural_arc_index_conj_eq
#print axioms actual_natural_arc_index_reverse_covariance
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
