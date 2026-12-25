import AdS4CFT3.TwistedABJMActualRelativeTopologicalPhysicalWeights
import AdS4CFT3.TwistedABJMActualAllGenusSupportEntropy
/-! # Full nonabelian original Bethe index: exact topological source absorption

The relative upper-node scaling is a bijection on every original active Weyl
orbit, even if solutions compete with the chosen large-N saddle. With the
compatible physical half lift, the exact complex flux weights and all-genus
index are invariant. No assertion of unique dominance or positive terms.
The genus-zero sum here, as in the underlying original active spectrum,
only includes regular nonsingular Bethe vacua. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ c:ℂ}{Y H:Flavors}

theorem relative_topological_weyl(c:ℂ){z w:CoeffPoint N}(W:WeylEquivalent z w):
    WeylEquivalent (relativeTopologicalRoot c z) (relativeTopologicalRoot c w):=by
  obtain ⟨ex,ey,X,Z⟩:=W
  refine ⟨ex,ey,?_,?_⟩
  · exact X
  · funext j
    rw [relative_topological_root_upper,Function.comp_apply,relative_topological_root_upper,Z,Function.comp_apply]

def relativeTopologicalActiveRoot(nc:c≠0)(ny:∀a,Y a≠0)(z:ActiveOriginalPoint N k τ Y):
    ActiveOriginalPoint N k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y):=
  ⟨relativeTopologicalRoot c z.val,relative_topological_active nc ny z.property⟩

def relativeTopologicalReverseRoot(nc:c≠0)(ny:∀a,Y a≠0)
    (z:ActiveOriginalPoint N k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y)):
    ActiveOriginalPoint N k τ Y:=
  ⟨relativeTopologicalRoot c⁻¹ z.val,by
    have A:=relative_topological_active (inv_ne_zero nc) (relative_topological_flavor_nonzero nc ny) z.property
    simpa only [relative_topological_flavor_inverse nc,relative_topological_holonomy_inverse k nc] using A⟩

def relativeTopologicalOrbitEquiv(nc:c≠0)(ny:∀a,Y a≠0):
    Quotient (activeWeylSetoid N k τ Y)≃
      Quotient (activeWeylSetoid N k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y)) where
  toFun:=Quotient.map (relativeTopologicalActiveRoot nc ny) (by
    intro z w E
    exact (activeWeylSetoid_is_original_permutation _ _).mpr
      (relative_topological_weyl c ((activeWeylSetoid_is_original_permutation z w).mp E)))
  invFun:=Quotient.map (relativeTopologicalReverseRoot nc ny) (by
    intro z w E
    exact (activeWeylSetoid_is_original_permutation _ _).mpr
      (relative_topological_weyl c⁻¹ ((activeWeylSetoid_is_original_permutation z w).mp E)))
  left_inv:=by
    intro z
    refine Quotient.inductionOn z ?_
    intro z
    apply congrArg (Quotient.mk (activeWeylSetoid N k τ Y))
    apply Subtype.ext
    exact relative_topological_root_inverse nc z.val
  right_inv:=by
    intro z
    refine Quotient.inductionOn z ?_
    intro z
    apply congrArg (Quotient.mk (activeWeylSetoid N k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y)))
    apply Subtype.ext
    have E:=relative_topological_root_inverse (inv_ne_zero nc) z.val
    change relativeTopologicalRoot c (relativeTopologicalRoot c⁻¹ z.val)=z.val
    simpa only [inv_inv] using E

theorem relative_topological_root_weight(nc:c≠0)(ny:∀a,Y a≠0){t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    rootRepresentativeWeight g n k (relativeTopologicalHolonomy k c τ)
      (relativeTopologicalFlavor c Y) (relativeTopologicalFlavor t H) (relativeTopologicalRoot c z)=
      rootRepresentativeWeight g n k τ Y H z:=by
  let x:=chosenLowerGaugeLift z
  let y:=chosenUpperGaugeLift z
  let v:=relativeTopologicalRoot c z
  let y':Fin N→ℂ:=fun j=>t*y j
  have nx:∀i,x i≠0:=fun i E=>R.1 i (by rw [←chosenLowerGaugeLift_square z i,show chosenLowerGaugeLift z i=0 from E,zero_pow (by decide)])
  have ny':∀j,y j≠0:=fun j E=>R.2.1 j (by rw [←chosenUpperGaugeLift_square z j,show chosenUpperGaugeLift z j=0 from E,zero_pow (by decide)])
  have P:∀i,x i^2=lowerTuple v i:=chosenLowerGaugeLift_square z
  have Q:∀j,y' j^2=upperTuple v j:=by
    intro j
    change (t*y j)^2=c*upperTuple z j
    rw [mul_pow,T,chosenUpperGaugeLift_square]
  have E:=actual_all_genus_independent_gauge_lifts g n Bn k (relativeTopologicalHolonomy k c τ)
    (relativeTopologicalFlavor c Y) (relativeTopologicalFlavor t H) v x (chosenLowerGaugeLift v)
    y' (chosenUpperGaugeLift v) (fun i=>(chosenLowerGaugeLift_square v i).trans (P i).symm)
    (fun j=>(chosenUpperGaugeLift_square v j).trans (Q j).symm) nx (fun j=>mul_ne_zero nt (ny' j))
  unfold rootRepresentativeWeight
  change actualAllGenusLiftedTerm g n k (relativeTopologicalHolonomy k c τ) _
    _ v (chosenLowerGaugeLift v) (chosenUpperGaugeLift v)=_
  rw [E]
  exact relative_topological_lifted_weight nc ny nt z R S x y g n

theorem relative_topological_orbit_weight(nc:c≠0)(ny:∀a,Y a≠0)(B:balanced Y)
    {t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (o:Quotient (activeWeylSetoid N k τ Y)):
    physicalWeylOrbitalWeight g n Bn (relative_topological_flavor_nonzero nc ny)
      (relative_topological_flavor_balanced nc B) (relativeTopologicalFlavor t H)
      (relativeTopologicalOrbitEquiv nc ny o)=physicalWeylOrbitalWeight g n Bn ny B H o:=by
  refine Quotient.inductionOn o ?_
  intro z
  exact relative_topological_root_weight nc ny nt T g n Bn z.val z.property.1.2.2.1 z.property.1.2.2.2

theorem relative_topological_full_index(nc:c≠0)(ny:∀a,Y a≠0)(B:balanced Y)
    {t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    originalActiveAllGenusIndex g n Bn N k (relativeTopologicalHolonomy k c τ)
      (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B)
      (relativeTopologicalFlavor t H)=originalActiveAllGenusIndex g n Bn N k τ ny B H:=by
  let Y':=relativeTopologicalFlavor c Y
  let τ':=relativeTopologicalHolonomy k c τ
  let ny':=relative_topological_flavor_nonzero nc ny
  let B':=relative_topological_flavor_balanced nc B
  let H':=relativeTopologicalFlavor t H
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let X':=Quotient (activeWeylSetoid N k τ' Y')
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  letI:Fintype X':=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ' ny' B')
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let w':X'→ℂ:=physicalWeylOrbitalWeight g n Bn ny' B' H'
  let e:X≃X':=relativeTopologicalOrbitEquiv nc ny
  unfold originalActiveAllGenusIndex
  change (∑o:X',w' o)=∑o:X,w o
  calc
    _=∑o:X,w' (e o):=(Equiv.sum_comp e w').symm
    _=_:=sum_congr rfl fun o _=>relative_topological_orbit_weight nc ny B nt T g n Bn o

theorem relative_topological_card_equal(nc:c≠0)(ny:∀a,Y a≠0):
    actualActiveOrbitCard N k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y)=
      actualActiveOrbitCard N k τ Y:=
  (Nat.card_congr (relativeTopologicalOrbitEquiv (N:=N) (k:=k) (τ:=τ) nc ny)).symm

#print axioms relative_topological_orbit_weight
#print axioms relative_topological_full_index
#print axioms relative_topological_card_equal
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
