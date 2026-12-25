import AdS4CFT3.TwistedABJMPrincipalCommonRadiusRankBound
import AdS4CFT3.TwistedABJMFullAllGenusQuotientSum
/-! # Exact absence of the common-radius all-genus orbital sector above rank 2k

The common-radius property of a genuine regular Bethe vacuum
is invariant under both original Weyl permutations. Descend
this property to the actual finite active orbital set and
sum the existing signed all-genus physical orbital weights
only over that sector. The physical rank bound N≤2k makes
this entire sector empty at fixed level as N grows, rather
than having a small estimated contribution. Other, radially
spread vacua are unaffected and may interfere. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {N:ℕ}

def commonRadiusOriginalPoint(z:CoeffPoint N):Prop:=
  ∃ρ:ℝ,(∀i,‖lowerTuple z i‖=ρ)∧∀j,‖upperTuple z j‖=ρ

theorem commonRadiusOriginalPoint_WeylInvariant {z w:CoeffPoint N}(H:WeylEquivalent z w):
    commonRadiusOriginalPoint z↔commonRadiusOriginalPoint w:=by
  obtain ⟨ex,ey,X,Y⟩:=H
  constructor
  · rintro ⟨r,L,U⟩
    refine ⟨r,?_,?_⟩
    · intro i
      have T:=L (ex.symm i)
      rw [X,Function.comp_apply,Equiv.apply_symm_apply] at T
      exact T
    · intro j
      have T:=U (ey.symm j)
      rw [Y,Function.comp_apply,Equiv.apply_symm_apply] at T
      exact T
  · rintro ⟨r,L,U⟩
    refine ⟨r,fun i=>?_,fun j=>?_⟩
    · rw [X,Function.comp_apply];exact L (ex i)
    · rw [Y,Function.comp_apply];exact U (ey j)

def commonRadiusActiveOrbit (N k:ℕ)(τ:ℂ)(Y:Flavors):
    Quotient (activeWeylSetoid N k τ Y)→Prop:=
  Quotient.lift (fun z=>commonRadiusOriginalPoint z.val)
    (fun z w H=>propext (commonRadiusOriginalPoint_WeylInvariant ((activeWeylSetoid_is_original_permutation z w).mp H)))

theorem original_common_radius_active_orbit_impossible
    {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}(U:∀a,‖Y a‖=1)(B:balanced Y)
    (hN:2*k<N)(o:Quotient (activeWeylSetoid N k τ Y)):
    ¬commonRadiusActiveOrbit N k τ Y o:=by
  refine Quotient.inductionOn o ?_
  intro a
  change ¬commonRadiusOriginalPoint a.val
  rintro ⟨r,X,Z⟩
  obtain ⟨I,J,R,S⟩:=a.property.1
  have H:=common_radius_regular_Bethe_rank_bound U B hk R S I X Z
  rw [Fintype.card_fin] at H
  omega

def commonRadiusPhysicalAllGenusIndex(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):ℂ:=
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  ∑o:Quotient (activeWeylSetoid N k τ Y),
    if commonRadiusActiveOrbit N k τ Y o then physicalWeylOrbitalWeight g n Bn ny B H o else 0

theorem common_radius_all_genus_index_vanishes
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {N k:ℕ}(hk:0<k)(hN:2*k<N){τ:ℂ}{Y:Flavors}(U:∀a,‖Y a‖=1)(B:balanced Y)(H:Flavors):
    commonRadiusPhysicalAllGenusIndex g n Bn N k τ (unit_chemical_ne_zero U) B H=0:=by
  unfold commonRadiusPhysicalAllGenusIndex
  apply sum_eq_zero
  intro o _
  exact if_neg (original_common_radius_active_orbit_impossible hk U B hN o)

theorem original_index_all_noncommon_radius
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {N k:ℕ}(hk:0<k)(hN:2*k<N){τ:ℂ}{Y:Flavors}(U:∀a,‖Y a‖=1)(B:balanced Y)(H:Flavors):
    originalActiveAllGenusIndex g n Bn N k τ (unit_chemical_ne_zero U) B H=
      letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _
        (finite_original_active_Weyl_spectrum N k τ (unit_chemical_ne_zero U) B)
      ∑o:Quotient (activeWeylSetoid N k τ Y),
        if ¬commonRadiusActiveOrbit N k τ Y o then physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o else 0:=by
  unfold originalActiveAllGenusIndex
  apply sum_congr rfl
  intro o _
  exact (if_pos (original_common_radius_active_orbit_impossible hk U B hN o)).symm

#print axioms common_radius_all_genus_index_vanishes
#print axioms original_index_all_noncommon_radius
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
