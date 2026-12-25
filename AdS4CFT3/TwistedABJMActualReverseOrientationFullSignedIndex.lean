import AdS4CFT3.TwistedABJMActualReverseOrientationSignedWeight
import AdS4CFT3.TwistedABJMFullAllGenusUnitTauReality

/-! # Exact complete signed-index covariance and a genuine cancellation locus

Reverse coherent reflection is a bijection of the
entire actual active Weyl spectrum, not a truncation
to the two uniformly oriented subsets. The full
original finite signed index transforms by the same
explicit sign times complex conjugation with no
coherence or omitted-spectrum assumptions. At a
unit source fixed under this reflection, reality of
the original index makes an odd sign an exact
full-spectrum cancellation, not a positivity claim.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem reverse_coherent_weyl {z w:CoeffPoint N}(W:WeylEquivalent z w):
    WeylEquivalent (reverseCoherentPoint z) (reverseCoherentPoint w):=by
  obtain ⟨σ,π,L,U⟩:=W
  refine ⟨σ,π,?_,?_⟩
  · funext i
    change conj (lowerTuple z i)=conj (lowerTuple w (σ i))
    rw [L];rfl
  · funext j
    change -conj (upperTuple z j)= -conj (upperTuple w (π j))
    rw [U];rfl

def reverseCoherentActiveRoot(ny:∀a,Y a≠0)(z:ActiveOriginalPoint N k τ Y):
    ActiveOriginalPoint N k (reverseCoherentTau k τ) (reverseCoherentFlavor Y):=
  ⟨reverseCoherentPoint z.val,reverse_coherent_preserves_active ny z.property⟩

def reverseCoherentInverseRoot(ny:∀a,Y a≠0)
    (z:ActiveOriginalPoint N k (reverseCoherentTau k τ) (reverseCoherentFlavor Y)):
    ActiveOriginalPoint N k τ Y:=
  ⟨reverseCoherentPoint z.val,by
    have E:=reverse_coherent_preserves_active (reverse_coherent_flavor_nonzero ny) z.property
    rw [reverse_coherent_tau_involutive k τ,reverse_coherent_flavor_involutive Y] at E
    exact E⟩

def reverseCoherentOrbitEquiv(ny:∀a,Y a≠0):
    Quotient (activeWeylSetoid N k τ Y)≃
      Quotient (activeWeylSetoid N k (reverseCoherentTau k τ) (reverseCoherentFlavor Y)) where
  toFun:=Quotient.map (reverseCoherentActiveRoot ny) (by
    intro z w E
    exact (activeWeylSetoid_is_original_permutation _ _).mpr
      (reverse_coherent_weyl ((activeWeylSetoid_is_original_permutation z w).mp E)))
  invFun:=Quotient.map (reverseCoherentInverseRoot ny) (by
    intro z w E
    exact (activeWeylSetoid_is_original_permutation _ _).mpr
      (reverse_coherent_weyl ((activeWeylSetoid_is_original_permutation z w).mp E)))
  left_inv:=by
    intro o
    refine Quotient.inductionOn o ?_
    intro z
    apply congrArg (Quotient.mk (activeWeylSetoid N k τ Y))
    apply Subtype.ext
    exact reverse_coherent_point_involutive z.val
  right_inv:=by
    intro o
    refine Quotient.inductionOn o ?_
    intro z
    apply congrArg (Quotient.mk (activeWeylSetoid N k (reverseCoherentTau k τ) (reverseCoherentFlavor Y)))
    apply Subtype.ext
    exact reverse_coherent_point_involutive z.val

theorem reverse_coherent_orbit_weight(ny:∀a,Y a≠0)(B:balanced Y)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (o:Quotient (activeWeylSetoid N k τ Y)):
    physicalWeylOrbitalWeight g n Bn (reverse_coherent_flavor_nonzero ny)
      (reverse_coherent_flavor_balanced B) (reverseCoherentHalfLift H)
      (reverseCoherentOrbitEquiv ny o)=
      reverseCoherentFluxSign N n*conj (physicalWeylOrbitalWeight g n Bn ny B H o):=by
  refine Quotient.inductionOn o ?_
  intro z
  exact reverse_coherent_root_weight ny g n Bn z.val z.property.1

theorem reverse_coherent_full_index_covariance(ny:∀a,Y a≠0)(B:balanced Y)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    originalActiveAllGenusIndex g n Bn N k (reverseCoherentTau k τ)
      (reverse_coherent_flavor_nonzero ny) (reverse_coherent_flavor_balanced B) (reverseCoherentHalfLift H)=
      reverseCoherentFluxSign N n*conj (originalActiveAllGenusIndex g n Bn N k τ ny B H):=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let X':=Quotient (activeWeylSetoid N k (reverseCoherentTau k τ) (reverseCoherentFlavor Y))
  let ny':=reverse_coherent_flavor_nonzero ny
  let B':=reverse_coherent_flavor_balanced B
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  letI:Fintype X':=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k (reverseCoherentTau k τ) ny' B')
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let w':X'→ℂ:=physicalWeylOrbitalWeight g n Bn ny' B' (reverseCoherentHalfLift H)
  let e:X≃X':=reverseCoherentOrbitEquiv ny
  unfold originalActiveAllGenusIndex
  change (∑o:X',w' o)=reverseCoherentFluxSign N n*conj (∑o:X,w o)
  rw [map_sum,mul_sum]
  calc
    _=∑o:X,w' (e o):=(Equiv.sum_comp e w').symm
    _=_:=sum_congr rfl (fun o _=>reverse_coherent_orbit_weight ny B g n Bn o)

#print axioms reverse_coherent_full_index_covariance
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
