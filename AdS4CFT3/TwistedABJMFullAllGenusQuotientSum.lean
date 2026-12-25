import AdS4CFT3.TwistedABJMAllGenusWeylInvariance
import AdS4CFT3.TwistedABJMActiveQuotientFinity
/-! # Actual finite all-genus active Bethe sum in symmetric quotient coordinates
No arbitrary ordering or Cartan lift is part of a physical orbital
weight. Use the genuine finite active Weyl-orbit type and its
canonical equivalence with the regular nonsingular monic quotient
zeros. The original gauge times actual Ramond integer-flux term
descends to each orbit, and the complete finite *signed* sum is
exactly the sum over those quotient zeros. This does not add
singular/nonregular solutions, claim that omitted zero-weight
strata are absent, or evaluate the large-N competition. -/
noncomputable section
open scoped Classical Matrix Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Polynomial
variable {N:ℕ}

def chosenLowerGaugeLift(z:CoeffPoint N)(i:Fin N):ℂ:=
  (exists_complex_square_root (lowerTuple z i)).choose
def chosenUpperGaugeLift(z:CoeffPoint N)(j:Fin N):ℂ:=
  (exists_complex_square_root (upperTuple z j)).choose

theorem chosenLowerGaugeLift_square(z:CoeffPoint N)(i:Fin N):
    (chosenLowerGaugeLift z i)^2=lowerTuple z i:=(exists_complex_square_root (lowerTuple z i)).choose_spec
theorem chosenUpperGaugeLift_square(z:CoeffPoint N)(j:Fin N):
    (chosenUpperGaugeLift z j)^2=upperTuple z j:=(exists_complex_square_root (upperTuple z j)).choose_spec

def rootRepresentativeWeight(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)(Y H:Flavors)(z:CoeffPoint N):ℂ:=
  actualAllGenusLiftedTerm g n k τ Y H z (chosenLowerGaugeLift z) (chosenUpperGaugeLift z)

theorem rootRepresentativeWeight_invariant(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    {z w:CoeffPoint N}(ZW:WeylEquivalent z w)
    (X:OriginalRegularVacuum k τ Y z)(Z:OriginalRegularVacuum k τ Y w):
    rootRepresentativeWeight g n k τ Y H z=rootRepresentativeWeight g n k τ Y H w:=
  actual_all_genus_Weyl_invariance g n Bn ny B H ZW X Z _ _ _ _
    (chosenLowerGaugeLift_square z) (chosenUpperGaugeLift_square z)
    (chosenLowerGaugeLift_square w) (chosenUpperGaugeLift_square w)

theorem active_physicalGaugeFactor_nonzero {k:ℕ}{τ:ℂ}{Y:Flavors}{z:CoeffPoint N}
    (H:ActiveOriginalVacuum k τ Y z):physicalGaugeFactor k τ Y z≠0:=by
  intro E
  have X:(originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det=0:=by
    unfold physicalGaugeFactor at E
    have R:=H.1.2.2.1
    have W:vectorWeyl (lowerTuple z)*vectorWeyl (upperTuple z)≠0:=
      mul_ne_zero (Star.OddChain.vector_weyl_nonzero_of_distinct _ H.1.1 R.1)
        (Star.OddChain.vector_weyl_nonzero_of_distinct _ H.1.2.1 R.2.1)
    exact (div_eq_zero_iff.mp E).resolve_right W
  apply H.2
  simp [handleElement,X]

theorem actual_active_integer_flux_weight_nonzero(g:ℕ)(n:Fin 4→ℤ)
    {k:ℕ}{τ:ℂ}{Y H:Flavors}(L:PhysicalHalfLift Y H){z:CoeffPoint N}
    (A:ActiveOriginalVacuum k τ Y z):
    rootRepresentativeWeight g n k τ Y H z≠0:=by
  have R:=A.1.2.2.1
  unfold rootRepresentativeWeight actualAllGenusLiftedTerm
  exact mul_ne_zero (zpow_ne_zero _ (active_physicalGaugeFactor_nonzero A))
    (prod_ne_zero_iff.mpr (fun a _=>zpow_ne_zero _ (liftedMatterProducts_nonzero L
      (chosenLowerGaugeLift_square z) (chosenUpperGaugeLift_square z) R.1 R.2.1
      (fun i j=>regular_homogeneous_edge (R.1 i) (R.2.2 i j)) a)))

def physicalWeylOrbitalWeight(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):
    Quotient (activeWeylSetoid N k τ Y)→ℂ:=
  Quotient.lift (fun z=>rootRepresentativeWeight g n k τ Y H z.val)
    (fun z w R=>rootRepresentativeWeight_invariant g n Bn ny B H
      ((activeWeylSetoid_is_original_permutation z w).mp R) z.property.1 w.property.1)

def activeQuotientRepresentative {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (c:ActiveQuotientPoint N k τ Y):ActiveOriginalPoint N k τ Y:=
  (activeQuotient_realized ny B c).choose

theorem activeQuotientRepresentative_spec {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (c:ActiveQuotientPoint N k τ Y):
    coefficientMap (activeQuotientRepresentative ny B c).val=c.val:=
  (activeQuotient_realized ny B c).choose_spec

def quotientOrbitalWeight(g:ℕ)(n:Fin 4→ℤ){k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(c:ActiveQuotientPoint N k τ Y):ℂ:=
  rootRepresentativeWeight g n k τ Y H (activeQuotientRepresentative ny B c).val

theorem physicalWeylOrbitalWeight_eq_quotient(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    physicalWeylOrbitalWeight g n Bn ny B H o=
      quotientOrbitalWeight g n ny B H (actualActiveWeylQuotientEquiv ny B o):=by
  refine Quotient.inductionOn o ?_
  intro z
  let c:=actualActiveWeylQuotientEquiv ny B (Quotient.mk _ z)
  have E:coefficientMap z.val=coefficientMap (activeQuotientRepresentative ny B c).val:=
    (activeQuotientRepresentative_spec ny B c).symm
  exact rootRepresentativeWeight_invariant g n Bn ny B H
    ((coefficientMap_equal_iff_Weyl z.property.1.1 z.property.1.2.1).mp E)
    z.property.1 (activeQuotientRepresentative ny B c).property.1

def originalActiveAllGenusIndex(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):ℂ:=
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  ∑o:Quotient (activeWeylSetoid N k τ Y),physicalWeylOrbitalWeight g n Bn ny B H o

def quotientActiveAllGenusIndex(g:ℕ)(n:Fin 4→ℤ)
    (N k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):ℂ:=
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  ∑c:ActiveQuotientPoint N k τ Y,quotientOrbitalWeight g n ny B H c

theorem original_active_all_genus_sum_is_quotient(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):
    originalActiveAllGenusIndex g n Bn N k τ ny B H=quotientActiveAllGenusIndex g n N k τ ny B H:=by
  unfold originalActiveAllGenusIndex quotientActiveAllGenusIndex
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  rw [←Equiv.sum_comp (actualActiveWeylQuotientEquiv ny B) (quotientOrbitalWeight g n ny B H)]
  exact sum_congr rfl (fun o _=>physicalWeylOrbitalWeight_eq_quotient g n Bn ny B H o)

#print axioms original_active_all_genus_sum_is_quotient
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
