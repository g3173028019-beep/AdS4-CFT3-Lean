import AdS4CFT3.M2CherednikDiagonalGeometry
import Mathlib.RingTheory.MvPolynomial.Homogeneous
/-! # Exact homogeneous lifting space for a finitely generated protected symbol ring
An algebraic expression in invariant currents can have terms of wildly
different orders that cancel. We project the *entire* expression onto
one momentum degree before lifting it. Thus the resulting words really
have the required order, not just an incidental ungraded expression. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
variable {N:ℕ}{I:Type*}

def wordPolynomial (f:I→Phase N)(l:List I):Phase N:=(l.map f).prod
def wordOrder (w:I→ℕ)(l:List I):ℕ:=(l.map w).sum
def degreeWords (f:I→Phase N)(w:I→ℕ)(d:ℕ):Submodule ℂ (Phase N):=
  Submodule.span ℂ {P|∃l:List I,wordOrder w l=d∧wordPolynomial f l=P}

theorem word_append (f:I→Phase N)(l r:List I):
    wordPolynomial f (l++r)=wordPolynomial f l*wordPolynomial f r:=by
  simp [wordPolynomial]

theorem monoid_is_words (f:I→Phase N)(P:Phase N)(h:P∈Submonoid.closure (Set.range f)):
    ∃l:List I,wordPolynomial f l=P:=by
  induction h using Submonoid.closure_induction with
  | mem v hv=>obtain ⟨i,rfl⟩:=hv;exact ⟨[i],by simp [wordPolynomial]⟩
  | one=>exact ⟨[],rfl⟩
  | mul a b _ _ ha hb=>
    obtain ⟨l,rfl⟩:=ha;obtain ⟨r,rfl⟩:=hb;exact ⟨l++r,word_append f l r⟩

theorem all_words_homogeneous (f:I→Phase N)(w:I→ℕ)(each:∀i,(f i).IsHomogeneous (w i))
    (l:List I):(wordPolynomial f l).IsHomogeneous (wordOrder w l):=by
  induction l with
  | nil=>exact MvPolynomial.isHomogeneous_one _ _
  | cons i l ih=>exact (each i).mul ih

theorem project_generated (f:I→Phase N)(w:I→ℕ)(each:∀i,(f i).IsHomogeneous (w i))
    (P:Phase N)(h:P∈Algebra.adjoin ℂ (Set.range f))(d:ℕ):
    MvPolynomial.homogeneousComponent d P∈degreeWords f w d:=by
  let cut:Phase N→ₗ[ℂ]Phase N:=(MvPolynomial.homogeneousComponent d).restrictScalars ℂ
  change cut P∈degreeWords f w d
  have inside:P∈Submodule.span ℂ ((Submonoid.closure (Set.range f)):Set (Phase N)):=by
    rw [←Algebra.adjoin_eq_span];exact h
  clear h
  induction inside using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨l,rfl⟩:=monoid_is_words f x hx
    change MvPolynomial.homogeneousComponent d (wordPolynomial f l)∈_
    rw [MvPolynomial.homogeneousComponent_of_mem (all_words_homogeneous f w each l)]
    split
    · rename_i same;exact Submodule.subset_span ⟨l,same.symm,rfl⟩
    · exact (degreeWords f w d).zero_mem
  | zero=>rw [map_zero];exact (degreeWords f w d).zero_mem
  | add x y _ _ xh yh=>rw [map_add];exact (degreeWords f w d).add_mem xh yh
  | smul z x _ xh=>rw [map_smul];exact (degreeWords f w d).smul_mem z xh

theorem homogeneous_generation (f:I→Phase N)(w:I→ℕ)(each:∀i,(f i).IsHomogeneous (w i))
    (P:Phase N)(h:P∈Algebra.adjoin ℂ (Set.range f)){d:ℕ}(pure:P.IsHomogeneous d):
    P∈degreeWords f w d:=by
  simpa only [MvPolynomial.homogeneousComponent_eq_self pure] using project_generated f w each P h d

theorem color_height_degree (b:Exponent N):height b=b.degree:=by
  rw [height,colorList,Multiset.length_toList,Finsupp.card_toMultiset];rfl

theorem homogeneous_momentum_bound (P:Phase N){d:ℕ}(pure:P.IsHomogeneous d)(b:Exponent N)
    (member:b∈P.support):height b=d:=by
  rw [color_height_degree,Finsupp.degree_apply];exact (pure.degree_eq_sum_deg_support member).symm

theorem homogeneous_cut_invariant (P:Phase N)(inv:phaseInvariant P)(d:ℕ):
    phaseInvariant (MvPolynomial.homogeneousComponent d P):=by
  intro g b
  rw [MvPolynomial.coeff_homogeneousComponent,MvPolynomial.coeff_homogeneousComponent,
    ←color_height_degree,←color_height_degree,transport_degree]
  split
  · exact inv g b
  · exact (map_zero _).symm

#print axioms homogeneous_generation
#print axioms homogeneous_cut_invariant
end AdS4CFT3.M2CherednikPBW
