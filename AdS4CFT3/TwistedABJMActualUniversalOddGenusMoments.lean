import AdS4CFT3.TwistedABJMRankOneUniversalOddGenusLaurent
/-! # Universal odd-genus moments of the full actual microscopic handle spectrum

For arbitrary N, k, nonzero balanced Y and valid Ramond lift,
the twist g=2p+1, n_a=-p has exactly the pth power of the
actual universal genus-three orbital handle at every genuine
active Weyl orbit. No determinant squaring, sign removal,
or saddle projection is introduced here. The true complete
signed finite index sequence is thus the ordinary power-sum
sequence of **all** original active handle eigenvalues.
At p=0 this correctly returns the active genus-one count,
not any excluded singular roots. This universal flux family
is different from the already established sequence with
three independent magnetic coordinates held fixed. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem actual_lifted_universal_odd_genus_power (p:ℕ)(z:CoeffPoint N)(u v:Fin N→ℂ):
    actualAllGenusLiftedTerm (2*p+1) (rankOneUniversalOddFlux p) k τ Y H z u v=
      (actualAllGenusLiftedTerm 3 universalThreePhysicalFlux k τ Y H z u v)^p:=by
  unfold actualAllGenusLiftedTerm universalThreePhysicalFlux rankOneUniversalOddFlux
  have E:((2*p+1:ℕ):ℤ)-1=2*(p:ℤ):=by push_cast;ring
  have F:1-((2*p+1:ℕ):ℤ)-(-(p:ℤ))=(-1:ℤ)*(p:ℤ):=by push_cast;ring
  have A:((3:ℕ):ℤ)-1=2:=by norm_num
  have B:1-((3:ℕ):ℤ)-(-1:ℤ)= -1:=by norm_num
  rw [E,F,A,B,zpow_mul,zpow_natCast,mul_pow,←Finset.prod_pow]
  simp_rw [zpow_mul,zpow_natCast]

theorem actual_universal_odd_genus_Weyl_weight_power
    (ny:∀a,Y a≠0)(B:balanced Y)(p:ℕ)(o:Quotient (activeWeylSetoid N k τ Y)):
    physicalWeylOrbitalWeight (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p) ny B H o=
      (physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced ny B H o)^p:=by
  refine Quotient.inductionOn o ?_
  intro z
  change rootRepresentativeWeight (2*p+1) (rankOneUniversalOddFlux p) k τ Y H z.val=
    (rootRepresentativeWeight 3 universalThreePhysicalFlux k τ Y H z.val)^p
  unfold rootRepresentativeWeight
  exact actual_lifted_universal_odd_genus_power p z.val _ _

def actualUniversalHandleEigenvalue (ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (o:Quotient (activeWeylSetoid N k τ Y)):ℂ:=
  physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced ny B H o

theorem actual_universal_handle_eigenvalue_original (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (z:ActiveOriginalPoint N k τ Y):
    actualUniversalHandleEigenvalue ny B H (Quotient.mk _ z)=
      handleElement k τ Y (lowerTuple z.val) (upperTuple z.val):=by
  change actualAllGenusLiftedTerm 3 (fun _=>-1) k τ Y H z.val (chosenLowerGaugeLift z.val) (chosenUpperGaugeLift z.val)=_
  exact actual_universal_lifted_term_is_original_handle L z.val _ _
    (chosenLowerGaugeLift_square z.val) (chosenUpperGaugeLift_square z.val)
    z.property.1.2.2.1.1 z.property.1.2.2.1.2.1

theorem actual_universal_handle_eigenvalue_nonzero (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (o:Quotient (activeWeylSetoid N k τ Y)):actualUniversalHandleEigenvalue ny B H o≠0:=by
  refine Quotient.inductionOn o ?_
  intro z
  change rootRepresentativeWeight 3 universalThreePhysicalFlux k τ Y H z.val≠0
  exact actual_active_integer_flux_weight_nonzero 3 universalThreePhysicalFlux L z.property

def actualUniversalOddGenusIndex (N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(p:ℕ):ℂ:=
  originalActiveAllGenusIndex (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p) N k τ ny B H

theorem actual_universal_odd_genus_index_power_sum (ny:∀a,Y a≠0)(B:balanced Y)(p:ℕ):
    letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
    actualUniversalOddGenusIndex N k τ ny B H p=
      ∑o:Quotient (activeWeylSetoid N k τ Y),(actualUniversalHandleEigenvalue ny B H o)^p:=by
  unfold actualUniversalOddGenusIndex originalActiveAllGenusIndex actualUniversalHandleEigenvalue
  exact sum_congr rfl (fun o _=>actual_universal_odd_genus_Weyl_weight_power ny B p o)

theorem actual_universal_odd_genus_initial_cardinality (ny:∀a,Y a≠0)(B:balanced Y):
    actualUniversalOddGenusIndex N k τ ny B H 0=(Nat.card (Quotient (activeWeylSetoid N k τ Y)):ℂ):=by
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  rw [actual_universal_odd_genus_index_power_sum (H:=H) ny B]
  simp [Nat.card_eq_fintype_card]

#print axioms actual_universal_handle_eigenvalue_original
#print axioms actual_universal_odd_genus_index_power_sum
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
