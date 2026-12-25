import AdS4CFT3.TwistedABJMSimpleChiralCollisionCycle
import AdS4CFT3.TwistedABJMGenericPrincipalMonomialRigidity
/-! # No directed closed chiral walk of disallowed length
At generic positive principal angles the actual flavor product
along every finite directed closed walk equals one, even if
vertices repeat. Hence the number of occurrences of the four
flavors must agree, so the total length is divisible by four.
This directly excludes a six-edge directed closed walk and
is useful in handling two overlapping squares rather than
only minimal simple-cycle existence. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {J:Type*}[Fintype J][DecidableEq J]

theorem actual_closed_chiral_walk_word_product {Y:Flavors}{ξ η:J→ℂ}
    (ny:∀a,Y a≠0)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (l:ℕ)(v:ℕ→J⊕J)(E:v l=v 0)(R:∀i<l,chiralArrow Y ξ η (v i) (v (i+1))):
    ∃lab:ℕ→Fin 4,(∀i<l,chiralFlavorOrientation (v i) (lab i)∧
        vertexValue ξ η (v (i+1))=vertexValue ξ η (v i)*(Y (lab i))⁻¹)∧
      ∏i∈range l,Y (lab i)=1:=by
  have Step(i:ℕ):∃a:Fin 4,i<l→chiralFlavorOrientation (v i) a∧
      vertexValue ξ η (v (i+1))=vertexValue ξ η (v i)*(Y a)⁻¹:=by
    by_cases h:i<l
    · obtain ⟨a,P,Q⟩:=actual_chiral_arrow_oriented_label ny (R i h)
      exact ⟨a,fun _=>⟨P,Q⟩⟩
    · exact ⟨0,fun j=>False.elim (h j)⟩
  choose lab T using Step
  have V:∀m≤l,vertexValue ξ η (v m)=vertexValue ξ η (v 0)*(∏i∈range m,(Y (lab i))⁻¹):=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih=>
      intro H
      rw [(T m (by omega)).2,ih (by omega),prod_range_succ,mul_assoc]
  have D:=V l le_rfl
  rw [E] at D
  have N:vertexValue ξ η (v 0)≠0:=by
    rcases v 0 with i|j
    · exact nx i
    · exact nz j
  have I:(∏i∈range l,(Y (lab i))⁻¹)=1:=by
    apply mul_left_cancel₀ N
    rw [←D,mul_one]
  rw [prod_inv_distrib] at I
  exact ⟨lab,T,inv_eq_one.mp I⟩

theorem generic_principal_closed_chiral_walk_length {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:J→ℂ}(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    {l:ℕ}(lp:0<l)(v:ℕ→J⊕J)(E:v l=v 0)
    (R:∀i<l,chiralArrow (phaseFugacity θ) ξ η (v i) (v (i+1))):
    ∃m:ℕ,0<m∧l=4*m:=by
  obtain ⟨lab,_,prod⟩:=actual_closed_chiral_walk_word_product (phaseFugacity_nonzero θ) nx nz l v E R
  obtain ⟨m,h,L,_⟩:=independent_principal_cycle_has_equal_counts P A lp lab prod
  exact ⟨m,h,L⟩

theorem generic_principal_no_six_edge_chiral_walk {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:J→ℂ}(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (v:ℕ→J⊕J)(E:v 6=v 0):
    ¬(∀i<6,chiralArrow (phaseFugacity θ) ξ η (v i) (v (i+1))):=by
  intro R
  obtain ⟨m,_,H⟩:=generic_principal_closed_chiral_walk_length P A nx nz (by decide) v E R
  omega

#print axioms generic_principal_no_six_edge_chiral_walk
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
