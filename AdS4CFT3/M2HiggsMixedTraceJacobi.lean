import AdS4CFT3.M2HiggsMixedTraceHamiltonian
/-! # Jacobi identity on the physical k=1 symmetric-product chiral ring
For constant normalization and projector the coordinate brackets are
constant. The Jacobiator is a triderivation, so checking its values on
labeled coordinates suffices. Weyl closure (proved separately) then
descends the actual polynomial Poisson algebra to the orbifold ring
including its coincident locus. -/
noncomputable section
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}

theorem flow_add_left (h ρ P Q Z:Functions N):
    braneBracket h ρ (P+Q) Z=braneBracket h ρ P Z+braneBracket h ρ Q Z:=by
  rw [alternating_flow h ρ (P+Q) Z,flow_add,alternating_flow h ρ Z P,alternating_flow h ρ Z Q];ring
theorem flow_mul_left (h ρ P Q Z:Functions N):
    braneBracket h ρ (P*Q) Z=P*braneBracket h ρ Q Z+Q*braneBracket h ρ P Z:=by
  rw [alternating_flow h ρ (P*Q) Z,flow_mul,alternating_flow h ρ Z P,alternating_flow h ρ Z Q];ring
theorem flow_constant_left (h ρ P:Functions N)(c:ℂ):braneBracket h ρ (C c) P=0:=by
  rw [alternating_flow,flow_constant,neg_zero]

def jacobiator (h ρ P Q Z:Functions N):Functions N:=
  braneBracket h ρ P (braneBracket h ρ Q Z)+braneBracket h ρ Q (braneBracket h ρ Z P)+
    braneBracket h ρ Z (braneBracket h ρ P Q)

theorem jac_cyclic (h ρ P Q Z:Functions N):jacobiator h ρ P Q Z=jacobiator h ρ Q Z P:=by
  unfold jacobiator;ring
theorem jac_constant (h ρ Q Z:Functions N)(c:ℂ):jacobiator h ρ (C c) Q Z=0:=by
  simp only [jacobiator,flow_constant_left,flow_constant]
  have vanish (W:Functions N):braneBracket h ρ W 0=0:=by simpa only [map_zero] using flow_constant h ρ W 0
  simp only [vanish,add_zero]
theorem jac_add (h ρ P Q U V:Functions N):jacobiator h ρ (P+Q) U V=
    jacobiator h ρ P U V+jacobiator h ρ Q U V:=by
  simp only [jacobiator,flow_add_left,flow_add];ring
theorem jac_product (h ρ P Q U V:Functions N):jacobiator h ρ (P*Q) U V=
    P*jacobiator h ρ Q U V+Q*jacobiator h ρ P U V:=by
  simp only [jacobiator,flow_mul_left,flow_mul,flow_add]
  rw [alternating_flow h ρ P U,alternating_flow h ρ Q U];ring

theorem jac_generated (h ρ Q Z:Functions N)(base:∀i:Coordinate N,jacobiator h ρ (X i) Q Z=0)
    (P:Functions N):jacobiator h ρ P Q Z=0:=by
  induction P using MvPolynomial.induction_on with
  | C d=>exact jac_constant _ _ _ _ d
  | add u v a b=>rw [jac_add,a,b,add_zero]
  | mul_X u i a=>rw [jac_product,base,a,mul_zero,mul_zero,add_zero]

theorem coordinate_brackets_constant (h ρ:ℂ)(a b:Coordinate N):
    ∃v:ℂ,braneBracket (C h) (C ρ) (X a) (X b)=C v:=by
  let S:Subalgebra ℂ (Functions N):=⊥
  have der(i j:Coordinate N):pderiv i (X j:Functions N)∈S:=by
    by_cases e:j=i
    · subst j;rw [pderiv_X_self];exact S.one_mem
    · rw [pderiv_X_of_ne e];exact S.zero_mem
  have half(i j:Coordinate N):halfBracket (C ρ) (X i) (X j)∈S:=by
    unfold halfBracket;apply S.sub_mem
    · exact S.sum_mem fun _ _=>S.mul_mem (der _ _) (der _ _)
    · exact S.mul_mem (S.mul_mem (S.algebraMap_mem ρ) (S.sum_mem fun _ _=>der _ _))
        (S.sum_mem fun _ _=>der _ _)
  have fixed:braneBracket (C h) (C ρ) (X a) (X b)∈S:=S.mul_mem (S.algebraMap_mem h) (S.sub_mem (half a b) (half b a))
  obtain ⟨v,e⟩:=Algebra.mem_bot.mp fixed
  exact ⟨v,e.symm⟩

theorem three_coordinates (h ρ:ℂ)(i j k:Coordinate N):
    jacobiator (C h) (C ρ) (X i) (X j) (X k)=0:=by
  obtain ⟨a,A⟩:=coordinate_brackets_constant h ρ j k
  obtain ⟨b,B⟩:=coordinate_brackets_constant h ρ k i
  obtain ⟨c,Cc⟩:=coordinate_brackets_constant h ρ i j
  rw [jacobiator,A,B,Cc,flow_constant,flow_constant,flow_constant,add_zero,add_zero]

theorem brane_jacobi (h ρ:ℂ)(P Q Z:Functions N):
    jacobiator (C h) (C ρ) P Q Z=0:=by
  apply jac_generated;intro i
  rw [jac_cyclic];apply jac_generated;intro j
  rw [jac_cyclic];apply jac_generated;intro k
  exact three_coordinates h ρ k i j

def chiralBracket (h ρ:ℂ)(P Q:invariantRing N):invariantRing N:=
  ⟨braneBracket (C h) (C ρ) P.val Q.val,closed_on_physical_ring h ρ P.property Q.property⟩

theorem all_invariant_jacobi (h ρ:ℂ)(P Q Z:invariantRing N):
    chiralBracket h ρ P (chiralBracket h ρ Q Z)+chiralBracket h ρ Q (chiralBracket h ρ Z P)+
      chiralBracket h ρ Z (chiralBracket h ρ P Q)=0:=by
  apply Subtype.ext;exact brane_jacobi h ρ P.val Q.val Z.val

#print axioms brane_jacobi
#print axioms all_invariant_jacobi
end AdS4CFT3.M2HiggsMixedTrace

