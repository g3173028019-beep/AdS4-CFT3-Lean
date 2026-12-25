import AdS4CFT3.TwistedABJMActualRelativeTopologicalFullIndex
import AdS4CFT3.TwistedABJMActualAllGenusCenterBlocks
import AdS4CFT3.TwistedABJMPhysicalClusterBalance
import AdS4CFT3.TwistedABJMFullAllGenusUnitTauReality
/-! # Genuine discrete relative Cartan determinant charge of each active vacuum

The exact product of the two original sets of Bethe equations gives
τ^N (det y/det x)^k=1. The ratio is Weyl-invariant and unchanged
by the common diagonal center action. With a fixed a^k=τ, its
normalized value a^N det y/det x is a kth root of unity. Thus
the full active Weyl spectrum canonically decomposes into at most
k determinant-charge sectors after fixing this normalization.
At unit τ its unnormalized determinant ratio is itself unitary,
although individual Cartan roots need not be. The actual
antiunitary conjugation/exchange preserves each sector separately:
D→1/conj(D)=D. This is not a statement that each weight is real. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ c:ℂ}{Y:Flavors}

def actualRelativeCartanDet(z:CoeffPoint N):ℂ:=
  (∏j:Fin N,upperTuple z j)/(∏i:Fin N,lowerTuple z i)

theorem actual_relative_cartan_det_nonzero {z:CoeffPoint N}
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    actualRelativeCartanDet z≠0:=by
  unfold actualRelativeCartanDet
  exact div_ne_zero (prod_ne_zero_iff.mpr fun j _=>R.2.1 j) (prod_ne_zero_iff.mpr fun i _=>R.1 i)

theorem actual_relative_cartan_det_constraint {z:CoeffPoint N}
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    τ^N*actualRelativeCartanDet z^k=1:=by
  have C:=physical_cluster_det_conservation S univ univ
  have E:(∏i:Fin N,lowerTuple z i)^k=τ^N*(∏j:Fin N,upperTuple z j)^k:=by
    simpa [outsideLower,outsideUpper,prod_pow] using C
  have nx:(∏i:Fin N,lowerTuple z i)≠0:=prod_ne_zero_iff.mpr fun i _=>R.1 i
  unfold actualRelativeCartanDet
  rw [div_pow,←mul_div_assoc,←E,div_self (pow_ne_zero _ nx)]

theorem actual_relative_cartan_det_weyl {z w:CoeffPoint N}(E:WeylEquivalent z w):
    actualRelativeCartanDet z=actualRelativeCartanDet w:=by
  obtain ⟨ex,ey,X,Z⟩:=E
  unfold actualRelativeCartanDet
  rw [X,Z];simp only [Function.comp_apply,Equiv.prod_comp ey,Equiv.prod_comp ex]

def actualOrbitalRelativeDet:
    Quotient (activeWeylSetoid N k τ Y)→ℂ:=
  Quotient.lift (fun z=>actualRelativeCartanDet z.val) (fun z w E=>
    actual_relative_cartan_det_weyl ((activeWeylSetoid_is_original_permutation z w).mp E))

theorem actual_orbital_relative_det_constraint(o:Quotient (activeWeylSetoid N k τ Y)):
    τ^N*(actualOrbitalRelativeDet o)^k=1:=by
  refine Quotient.inductionOn o ?_
  intro z
  exact actual_relative_cartan_det_constraint z.property.1.2.2.1 z.property.1.2.2.2

theorem actual_orbital_relative_det_nonzero(o:Quotient (activeWeylSetoid N k τ Y)):
    actualOrbitalRelativeDet o≠0:=by
  refine Quotient.inductionOn o ?_
  intro z
  exact actual_relative_cartan_det_nonzero z.property.1.2.2.1

def actualNormalizedRelativeDet(a:ℂ)(o:Quotient (activeWeylSetoid N k τ Y)):ℂ:=
  a^N*actualOrbitalRelativeDet o

theorem actual_normalized_relative_det_root {a:ℂ}(A:a^k=τ)(o:Quotient (activeWeylSetoid N k τ Y)):
    (actualNormalizedRelativeDet a o)^k=1:=by
  unfold actualNormalizedRelativeDet
  rw [mul_pow,←pow_mul,Nat.mul_comm N k,pow_mul,A,actual_orbital_relative_det_constraint]

theorem actual_normalized_relative_det_norm(hk:0<k){a:ℂ}(A:a^k=τ)(o:Quotient (activeWeylSetoid N k τ Y)):
    ‖actualNormalizedRelativeDet a o‖=1:=by
  have E:‖actualNormalizedRelativeDet a o‖^k=(1:ℝ)^k:=by
    rw [←norm_pow,actual_normalized_relative_det_root A,norm_one,one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp E

theorem actual_orbital_relative_det_unit(hk:0<k)(T:‖τ‖=1)(o:Quotient (activeWeylSetoid N k τ Y)):
    ‖actualOrbitalRelativeDet o‖=1:=by
  have E:=congrArg norm (actual_orbital_relative_det_constraint o)
  rw [norm_mul,norm_pow,norm_pow,T,one_pow,one_mul,norm_one] at E
  have Q:‖actualOrbitalRelativeDet o‖^k=(1:ℝ)^k:=by rw [E,one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp Q

theorem actual_relative_cartan_det_center(nc:c≠0)(z:CoeffPoint N):
    actualRelativeCartanDet (actualCenterPoint c z)=actualRelativeCartanDet z:=by
  unfold actualRelativeCartanDet
  simp_rw [actual_center_lower,actual_center_upper]
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  exact mul_div_mul_left _ _ (pow_ne_zero _ nc)

theorem actual_orbital_relative_det_center(a:rootsOfUnity k ℂ)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualOrbitalRelativeDet (a•o)=actualOrbitalRelativeDet o:=by
  refine Quotient.inductionOn o ?_
  intro z
  exact actual_relative_cartan_det_center (Units.ne_zero a.val) z.val

theorem actual_relative_cartan_det_rescaling(c:ℂ)(z:CoeffPoint N):
    actualRelativeCartanDet (relativeTopologicalRoot c z)=c^N*actualRelativeCartanDet z:=by
  unfold actualRelativeCartanDet
  simp_rw [relative_topological_root_lower,relative_topological_root_upper]
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_div_assoc]

theorem actual_orbital_relative_det_rescaling(nc:c≠0)(ny:∀a,Y a≠0)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    actualOrbitalRelativeDet (relativeTopologicalOrbitEquiv nc ny o)=c^N*actualOrbitalRelativeDet o:=by
  refine Quotient.inductionOn o ?_
  intro z
  exact actual_relative_cartan_det_rescaling c z.val

theorem actual_normalized_relative_det_rescaling(nc:c≠0)(ny:∀a,Y a≠0)(a:ℂ)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    actualNormalizedRelativeDet (a/c) (relativeTopologicalOrbitEquiv nc ny o)=actualNormalizedRelativeDet a o:=by
  unfold actualNormalizedRelativeDet
  rw [actual_orbital_relative_det_rescaling nc ny,div_pow,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ nc)]

theorem actual_relative_cartan_det_anti {ell:ℂ}(nell:ell≠0)(z:CoeffPoint N):
    actualRelativeCartanDet (compensatedAntiPoint ell z)=(conj (actualRelativeCartanDet z))⁻¹:=by
  unfold actualRelativeCartanDet
  simp_rw [compensated_anti_lower,compensated_anti_upper]
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ nell),map_div₀,map_prod,map_prod,inv_div]

theorem actual_orbital_relative_det_anti {ell:ℂ}(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualOrbitalRelativeDet (compensatedAntiOrbit T nell L U B o)=actualOrbitalRelativeDet o:=by
  have E:actualOrbitalRelativeDet (compensatedAntiOrbit T nell L U B o)=
    (conj (actualOrbitalRelativeDet o))⁻¹:=by
    refine Quotient.inductionOn o ?_
    intro z
    exact actual_relative_cartan_det_anti nell z.val
  rw [E,←Complex.inv_eq_conj (actual_orbital_relative_det_unit hk T o),inv_inv]

theorem actual_normalized_relative_det_anti {ell:ℂ}(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(a:ℂ)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualNormalizedRelativeDet a (compensatedAntiOrbit T nell L U B o)=actualNormalizedRelativeDet a o:=by
  unfold actualNormalizedRelativeDet
  rw [actual_orbital_relative_det_anti hk T nell L U B]

#print axioms actual_normalized_relative_det_root
#print axioms actual_orbital_relative_det_center
#print axioms actual_orbital_relative_det_anti
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
