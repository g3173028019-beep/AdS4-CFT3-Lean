import AdS4CFT3.M2HiggsCenterCoordinates
/-! # Polynomial factorization of the complete paired Higgs coordinate algebra
At N>0, the entire affine k=1 Higgs chiral ring is the polynomial
algebra in the two independent free barycenter coordinates over the
centered invariant ring. The inverse is coefficient extraction after
formal translation. Also identifies finite generators of the relative
factor itself, rather than just a splitting on individual operators. -/
noncomputable section
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}
abbrev PolynomialCenter (N:ℕ):=MvPolynomial Bool (relativeRing N)
def combination (N:ℕ):PolynomialCenter N→+*Functions N:=
  MvPolynomial.eval₂Hom (relativeRing N).val.toRingHom (barycenter N)
theorem combine_C (a:relativeRing N):combination N (C a)=a.val:=by rw [combination,MvPolynomial.eval₂Hom_C];rfl
theorem combine_X (s:Bool):combination N (X s)=barycenter N s:=by rw [combination,MvPolynomial.eval₂Hom_X']

theorem combines_invariants (P:PolynomialCenter N):combination N P∈invariantRing N:=by
  induction P using MvPolynomial.induction_on with
  | C v=>rw [combine_C];exact v.property.1
  | add P Q p q=>rw [map_add];exact (invariantRing N).add_mem p q
  | mul_X P s p=>rw [map_mul,combine_X];exact (invariantRing N).mul_mem p (fun g=>center_weyl g s)

def assembleCenter (N:ℕ):PolynomialCenter N→ₐ[ℂ] invariantRing N where
  toRingHom:=(combination N).codRestrict (invariantRing N).toSubring combines_invariants
  commutes' c:=by
    apply Subtype.ext;change combination N (C (algebraMap ℂ (relativeRing N) c))=C c;rw [combine_C];rfl

theorem translation_recovers [NeZero N] (P:PolynomialCenter N):
    decomposeCenter N (combination N P)=MvPolynomial.map (relativeRing N).val.toRingHom P:=by
  induction P using MvPolynomial.induction_on with
  | C v=>
    rw [combine_C,MvPolynomial.map_C]
    have e:projectCenter N v.val=v.val:=v.property.2
    have fixed:=projected_is_coefficient v.val
    rw [e] at fixed;exact fixed
  | add P Q p q=>simp only [map_add,p,q]
  | mul_X P s p=>simp only [map_mul,p,combine_X,independent_barycenter,MvPolynomial.map_X]

theorem combine_by_coefficients (P:PolynomialCenter N):
    combination N P=MvPolynomial.eval (barycenter N) (MvPolynomial.map (relativeRing N).val.toRingHom P):=by
  induction P using MvPolynomial.induction_on with
  | C c=>rw [combine_C,MvPolynomial.map_C,MvPolynomial.eval_C];rfl
  | add P Q p q=>simp only [map_add,p,q]
  | mul_X P s p=>simp only [map_mul,p,combine_X,MvPolynomial.map_X,MvPolynomial.eval_X]

def relativeExpansion [NeZero N](F:invariantRing N):PolynomialCenter N:=
  ∑m∈(decomposeCenter N F.val).support,monomial m
    ⟨(decomposeCenter N F.val).coeff m,coefficient_in_relative_ring F m⟩

theorem exact_relative_coefficients [NeZero N] (F:invariantRing N):
    MvPolynomial.map (relativeRing N).val.toRingHom (relativeExpansion F)=decomposeCenter N F.val:=by
  rw [relativeExpansion,map_sum];simp only [MvPolynomial.map_monomial]
  exact MvPolynomial.support_sum_monomial_coeff _

theorem split_bijective [NeZero N]:Function.Bijective (assembleCenter N):=by
  constructor
  · intro P Q e
    apply MvPolynomial.map_injective (relativeRing N).val.toRingHom (fun _ _ h=>Subtype.ext h)
    have eq:combination N P=combination N Q:=congrArg Subtype.val e
    rw [←translation_recovers,eq,translation_recovers]
  · intro F;refine ⟨relativeExpansion F,?_⟩
    apply Subtype.ext;change combination N (relativeExpansion F)=F.val
    rw [combine_by_coefficients,exact_relative_coefficients,decompose_reassembles]

def physical_center_factorization (N:ℕ)[NeZero N]:PolynomialCenter N≃ₐ[ℂ]invariantRing N:=
  AlgEquiv.ofBijective (assembleCenter N) split_bijective

def finiteCentered (N:ℕ):Subalgebra ℂ (Functions N):=
  Algebra.adjoin ℂ {F|∃w:Weight,degree w≤N ∧ relativeTrace N w=F}

theorem entire_relative_ring (N:ℕ)[NeZero N]:finiteCentered N=relativeRing N:=by
  apply le_antisymm
  · apply Algebra.adjoin_le;rintro _ ⟨w,_,rfl⟩;exact relative_trace_in_relative _
  · have range:invariantRing N≤(finiteCentered N).comap (projectCenter N):=by
      rw [←finite_classical_higgs_generators]
      apply Algebra.adjoin_le;rintro F ⟨w,hw,rfl⟩
      exact Algebra.subset_adjoin ⟨w,hw,rfl⟩
    intro F h
    have image:projectCenter N F∈finiteCentered N:=range h.1
    have fixed:projectCenter N F=F:=h.2
    rwa [fixed] at image

#print axioms physical_center_factorization
#print axioms entire_relative_ring
end AdS4CFT3.M2HiggsMixedTrace

