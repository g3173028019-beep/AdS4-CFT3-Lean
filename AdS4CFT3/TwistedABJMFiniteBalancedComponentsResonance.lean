import AdS4CFT3.TwistedABJMFiniteMatchingBoundedResonance
import AdS4CFT3.TwistedABJMFiniteCollisionRows
/-! # The general finite balanced-component obstruction
The determinant resonance theorem for a normalized escaping
scale depends only on the actual Cartan product, nonzero roots
and equal lower/upper cardinality in each true divisor component.
These properties also imply resonance at a finite nonzero
boundary, with no radial scaling hypothesis. In the nonresonant
finite box any finite singular limit must contain an unbalanced
divisor component, in particular cannot have a fully connected
collision graph covering both gauge spectra. This holds for every
positive rank, including repeated-root limits and multicomponent
graphs, and does not assume a perfect matching exists. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Filter
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

theorem finite_nonzero_scale_data {Y:Flavors}{τ:ℂ}{k:ℕ}
    (ξ η:J→ℂ)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (B:∀c:Component Y ξ η,(lowerComponent Y ξ η c).card=(upperComponent Y ξ η c).card)
    (det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k):
    NormalizedScaleData Y τ k ξ η:=by
  have X:activeLower ξ=univ:=by ext i;simp [activeLower,nx]
  have Z:activeUpper η=univ:=by ext i;simp [activeUpper,nz]
  refine ⟨B,?_,?_⟩
  · rw [X,Z]
  · simpa only [X,Z,card_univ] using det

theorem original_finite_balanced_components_forces_bounded_resonance
    {Y:Flavors}(ny:∀a,Y a≠0){τ:ℂ}{k:ℕ}
    (ξ η:J→ℂ)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (B:∀c:Component Y ξ η,(lowerComponent Y ξ η c).card=(upperComponent Y ξ η c).card)
    (det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k):
    boundedDegreeResonance Y τ k (Fintype.card J):=
  normalized_scale_data_forces_bounded_resonance ny ξ η
    (finite_nonzero_scale_data ξ η nx nz B det) (Or.inl ⟨Classical.arbitrary J,nx _⟩)

theorem finite_nonresonance_requires_unbalanced_component
    {Y:Flavors}(ny:∀a,Y a≠0){τ:ℂ}{k:ℕ}
    (NR:¬boundedDegreeResonance Y τ k (Fintype.card J))
    (ξ η:J→ℂ)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k):
    ∃c:Component Y ξ η,(lowerComponent Y ξ η c).card≠(upperComponent Y ξ η c).card:=by
  by_contra! H
  exact NR (original_finite_balanced_components_forces_bounded_resonance ny ξ η nx nz H det)

theorem connected_finite_nonzero_component_balance
    {Y:Flavors}(ξ η:J→ℂ)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (H:∀v w:J⊕J,component Y ξ η v=component Y ξ η w):
    ∀c:Component Y ξ η,(lowerComponent Y ξ η c).card=(upperComponent Y ξ η c).card:=by
  intro c
  have L:lowerComponent Y ξ η c=univ:=by
    ext i
    have E:component Y ξ η (.inl i)=c:=(H _ c.out).trans c.out_eq
    simp [lowerComponent,activeLower,nx,E]
  have U:upperComponent Y ξ η c=univ:=by
    ext j
    have E:component Y ξ η (.inr j)=c:=(H _ c.out).trans c.out_eq
    simp [upperComponent,activeUpper,nz,E]
  rw [L,U]

theorem finite_nonresonance_excludes_connected_full_collision
    {Y:Flavors}(ny:∀a,Y a≠0){τ:ℂ}{k:ℕ}
    (NR:¬boundedDegreeResonance Y τ k (Fintype.card J))
    (ξ η:J→ℂ)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k)
    (H:∀v w:J⊕J,component Y ξ η v=component Y ξ η w):False:=
  NR (original_finite_balanced_components_forces_bounded_resonance ny ξ η nx nz
    (connected_finite_nonzero_component_balance ξ η nx nz H) det)

variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem true_finite_nonresonant_limit_has_unbalanced_component
    {Y₀:Flavors}(ny:∀a,Y₀ a≠0){τ:ℂ}{k:ℕ}
    (NR:¬boundedDegreeResonance Y₀ τ k (Fintype.card J))
    (Y:ι→Flavors)(x y:ι→J→ℂ)(ξ η:J→ℂ)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    ∃c:Component Y₀ ξ η,(lowerComponent Y₀ ξ η c).card≠(upperComponent Y₀ ξ η c).card:=
  finite_nonresonance_requires_unbalanced_component ny NR ξ η nx nz
    (true_finite_limit_cartan_det k τ Y x y ξ η NX NZ S)

#print axioms original_finite_balanced_components_forces_bounded_resonance
#print axioms finite_nonresonance_excludes_connected_full_collision
#print axioms true_finite_nonresonant_limit_has_unbalanced_component
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
