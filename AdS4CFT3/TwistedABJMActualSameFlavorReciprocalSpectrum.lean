import AdS4CFT3.TwistedABJMActualSameFlavorReciprocalHandle
import AdS4CFT3.TwistedABJMPrincipalNonresonance
/-! Complete actual Weyl-spectrum equivalence of the same-flavor
reciprocal node map. The inverse is explicit, not an implicit choice
of a dominant root. At τ=1 and genuinely integer-independent physical
angles the transformed topological source is NOT the same one. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{Y:Flavors}{τ c:ℂ}

lemma actual_same_flavor_reciprocal_tau_nonzero(ny:∀a,Y a≠0)(nt:τ≠0):actualSameFlavorReciprocalTau k Y τ≠0:=
  inv_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (ny 0) (ny 1))) nt)
lemma actual_same_flavor_reciprocal_tau_twice(ny:∀a,Y a≠0)(nt:τ≠0):
    actualSameFlavorReciprocalTau k Y (actualSameFlavorReciprocalTau k Y τ)=τ:=by
  have K:actualSameFlavorPairProduct Y≠0:=mul_ne_zero (ny 0) (ny 1)
  unfold actualSameFlavorReciprocalTau
  rw [mul_inv_rev,inv_inv]
  field_simp [K] <;>ring

lemma actual_same_flavor_reciprocal_inverse_pow(C:c^k=τ):
    ((actualSameFlavorPairProduct Y*c)⁻¹)^k=actualSameFlavorReciprocalTau k Y τ:=by
  rw [inv_pow,mul_pow,C,actualSameFlavorReciprocalTau]

theorem actual_same_flavor_reciprocal_point_twice(ny:∀a,Y a≠0)(nc:c≠0)(z:CoeffPoint N):
    actualSameFlavorReciprocalPoint Y (actualSameFlavorPairProduct Y*c)⁻¹ (actualSameFlavorReciprocalPoint Y c z)=z:=by
  have K:actualSameFlavorPairProduct Y≠0:=mul_ne_zero (ny 0) (ny 1)
  funext u
  cases u with
  | inl i=>
    change (actualSameFlavorPairProduct Y*c)⁻¹*(actualSameFlavorPairProduct Y*c*lowerTuple z i)=lowerTuple z i
    rw [←mul_assoc,inv_mul_cancel₀ (mul_ne_zero K nc),one_mul]
  | inr j=>
    change actualSameFlavorPairProduct Y*(actualSameFlavorPairProduct Y*c)⁻¹*(c*upperTuple z j)=upperTuple z j
    field_simp [K,nc] <;>ring

theorem actual_same_flavor_reciprocal_weyl(c:ℂ){z w:CoeffPoint N}(W:WeylEquivalent z w):
    WeylEquivalent (actualSameFlavorReciprocalPoint Y c z) (actualSameFlavorReciprocalPoint Y c w):=by
  obtain ⟨ex,ey,X,Z⟩:=W
  refine ⟨ey,ex,?_,?_⟩
  · funext i
    rw [actual_same_flavor_reciprocal_point_lower,Function.comp_apply,actual_same_flavor_reciprocal_point_lower,Z,Function.comp_apply]
  · funext j
    rw [actual_same_flavor_reciprocal_point_upper,Function.comp_apply,actual_same_flavor_reciprocal_point_upper,X,Function.comp_apply]

def actualSameFlavorReciprocalActiveRoot (ny:∀a,Y a≠0)(B:balanced Y)(nc:c≠0)(nt:τ≠0)(C:c^k=τ)
    (z:ActiveOriginalPoint N k τ Y):ActiveOriginalPoint N k (actualSameFlavorReciprocalTau k Y τ) Y:=
  ⟨actualSameFlavorReciprocalPoint Y c z.val,actual_same_flavor_reciprocal_active ny B nc nt C z.property⟩

def actualSameFlavorReciprocalReverseRoot (ny:∀a,Y a≠0)(B:balanced Y)(nc:c≠0)(nt:τ≠0)(C:c^k=τ)
    (z:ActiveOriginalPoint N k (actualSameFlavorReciprocalTau k Y τ) Y):ActiveOriginalPoint N k τ Y:=
  ⟨actualSameFlavorReciprocalPoint Y (actualSameFlavorPairProduct Y*c)⁻¹ z.val,by
    have K:actualSameFlavorPairProduct Y≠0:=mul_ne_zero (ny 0) (ny 1)
    have V:=actual_same_flavor_reciprocal_active ny B (inv_ne_zero (mul_ne_zero K nc))
      (actual_same_flavor_reciprocal_tau_nonzero ny nt) (actual_same_flavor_reciprocal_inverse_pow (Y:=Y) C) z.property
    rwa [actual_same_flavor_reciprocal_tau_twice ny nt] at V⟩

def actualSameFlavorReciprocalOrbitEquiv (ny:∀a,Y a≠0)(B:balanced Y)(nc:c≠0)(nt:τ≠0)(C:c^k=τ):
    Quotient (activeWeylSetoid N k τ Y)≃Quotient (activeWeylSetoid N k (actualSameFlavorReciprocalTau k Y τ) Y) where
  toFun:=Quotient.map (actualSameFlavorReciprocalActiveRoot ny B nc nt C) fun z w E=>
    (activeWeylSetoid_is_original_permutation _ _).mpr (actual_same_flavor_reciprocal_weyl c ((activeWeylSetoid_is_original_permutation z w).mp E))
  invFun:=Quotient.map (actualSameFlavorReciprocalReverseRoot ny B nc nt C) fun z w E=>
    (activeWeylSetoid_is_original_permutation _ _).mpr (actual_same_flavor_reciprocal_weyl _ ((activeWeylSetoid_is_original_permutation z w).mp E))
  left_inv z:=by
    refine Quotient.inductionOn z ?_
    intro z
    apply congrArg (Quotient.mk (activeWeylSetoid N k τ Y))
    apply Subtype.ext
    exact actual_same_flavor_reciprocal_point_twice ny nc z.val
  right_inv z:=by
    refine Quotient.inductionOn z ?_
    intro z
    apply congrArg (Quotient.mk (activeWeylSetoid N k (actualSameFlavorReciprocalTau k Y τ) Y))
    apply Subtype.ext
    have K:actualSameFlavorPairProduct Y≠0:=mul_ne_zero (ny 0) (ny 1)
    have nc':(actualSameFlavorPairProduct Y*c)⁻¹≠0:=inv_ne_zero (mul_ne_zero K nc)
    have E:((actualSameFlavorPairProduct Y)*((actualSameFlavorPairProduct Y*c)⁻¹))⁻¹=c:=by field_simp [K,nc]
    have R:=actual_same_flavor_reciprocal_point_twice ny nc' z.val
    rw [E] at R
    exact R

theorem actual_generic_same_flavor_reciprocal_tau_not_one (θ:Angles)(P:principalAngles θ)(A:integerIndependent θ)
    (hk:0<k):actualSameFlavorReciprocalTau k (phaseFugacity θ) 1≠1:=by
  intro E
  have H:actualSameFlavorPairProduct (phaseFugacity θ)^k=1:=by
    have F:=(actual_same_flavor_reciprocal_tau_fixed_iff (phaseFugacity_nonzero θ) (k:=k) one_ne_zero).mp E
    simpa only [one_pow,mul_one] using F
  let e:Fin 4→ℤ:=![1,1,0,0]
  have R:exponentValue (phaseFugacity θ) e=actualSameFlavorPairProduct (phaseFugacity θ):=by
    simp [exponentValue,poleFactor,e,actualSameFlavorPairProduct,Fin.prod_univ_four]
  have D:=generic_resonant_degree_zero P A hk (e:=e) (by rw [R];exact H)
  norm_num [exponentDegree,e,Fin.sum_univ_four] at D

#print axioms actual_generic_same_flavor_reciprocal_tau_not_one
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
