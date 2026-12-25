import AdS4CFT3.TwistedABJMForestOccupations
/-! # Actual boundary orbit separation of all different forest partitions
Within one forest the rank N resonance bound suffices. Comparing
two independently allowed forests can involve opposite species
whose exponent difference approaches 2N, so this theorem explicitly
uses the stronger common rank 2N nonresonance. Every component has
at least one physical vertex (including m=0); normalized holonomy
equality under any two Weyl permutations then identifies its
species and center label. No distinct-partition counting is assumed. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Complex

variable {N k:ℕ}(P:Parameters (2*N) k)(O Q:BalancedOccupation N k)

private theorem rank_le_double(N:ℕ):N≤2*N:=by omega

abbrev rankParameters:=P.restrictRank (rank_le_double N)

theorem lower_coordinates_identify_component
    (i:O.shape.LowerVertices)(j:Q.shape.LowerVertices)
    (H:(O.forestSeed (rankParameters P)).lowerRoot i=(Q.forestSeed (rankParameters P)).lowerRoot j):
    i.1.val=j.1.val:=by
  change (rankParameters P).coordinate ((O.forestSeed (rankParameters P)).componentAmplitude i.1)
      (O.shape.lowerLattice i.1 i.2)=
    (rankParameters P).coordinate ((Q.forestSeed (rankParameters P)).componentAmplitude j.1)
      (Q.shape.lowerLattice j.1 j.2) at H
  rw [O.forestSeed_amplitude,Q.forestSeed_amplitude,Parameters.restrictRank_coordinate,
    Parameters.restrictRank_coordinate,Parameters.restrictRank_amplitude,Parameters.restrictRank_amplitude] at H
  have U: -((2*N:ℕ):ℤ)≤speciesExponent i.1.val.1-speciesExponent j.1.val.1∧
      speciesExponent i.1.val.1-speciesExponent j.1.val.1≤((2*N:ℕ):ℤ):=by
    exact_mod_cast speciesExponent_gap i.1.val.1 j.1.val.1
  obtain ⟨E,_,R⟩:=P.all_species_coordinates_distinct U H
  exact Prod.ext (speciesExponent_injective N E) R

theorem upper_coordinates_identify_component
    (i:O.shape.UpperVertices)(j:Q.shape.UpperVertices)
    (H:(O.forestSeed (rankParameters P)).upperRoot i=(Q.forestSeed (rankParameters P)).upperRoot j):
    i.1.val=j.1.val:=by
  have E:=mul_left_cancel₀ (rankParameters P).b_ne H
  change (rankParameters P).coordinate ((O.forestSeed (rankParameters P)).componentAmplitude i.1)
      (O.shape.upperLattice i.1 i.2)=
    (rankParameters P).coordinate ((Q.forestSeed (rankParameters P)).componentAmplitude j.1)
      (Q.shape.upperLattice j.1 j.2) at E
  rw [O.forestSeed_amplitude,Q.forestSeed_amplitude,Parameters.restrictRank_coordinate,
    Parameters.restrictRank_coordinate,Parameters.restrictRank_amplitude,Parameters.restrictRank_amplitude] at E
  have U: -((2*N:ℕ):ℤ)≤speciesExponent i.1.val.1-speciesExponent j.1.val.1∧
      speciesExponent i.1.val.1-speciesExponent j.1.val.1≤((2*N:ℕ):ℤ):=by
    exact_mod_cast speciesExponent_gap i.1.val.1 j.1.val.1
  obtain ⟨E,_,R⟩:=P.all_species_coordinates_distinct U E
  exact Prod.ext (speciesExponent_injective N E) R

theorem seed_spectra_inclusion_implies_occupation
    (L:∀i:O.shape.LowerVertices,∃j:Q.shape.LowerVertices,
      (O.forestSeed (rankParameters P)).lowerRoot i=(Q.forestSeed (rankParameters P)).lowerRoot j)
    (U:∀i:O.shape.UpperVertices,∃j:Q.shape.UpperVertices,
      (O.forestSeed (rankParameters P)).upperRoot i=(Q.forestSeed (rankParameters P)).upperRoot j):
    O.colors⊆Q.colors:=by
  intro c hc
  let v:O.Components:=⟨c,hc⟩
  cases H:O.shape.excess v
  · have I:0<O.shape.lowerSize v:=by simp [Shape.lowerSize,H]
    let i:O.shape.LowerVertices:=⟨v,⟨0,I⟩⟩
    obtain ⟨j,E⟩:=L i
    have Z:=lower_coordinates_identify_component P O Q i j E
    have F:c=j.1.val:=Z
    rw [F];exact j.1.property
  · have I:0<O.shape.upperSize v:=by simp [Shape.upperSize,H]
    let i:O.shape.UpperVertices:=⟨v,⟨0,I⟩⟩
    obtain ⟨j,E⟩:=U i
    have Z:=upper_coordinates_identify_component P O Q i j E
    have F:c=j.1.val:=Z
    rw [F];exact j.1.property

theorem seed_spectra_eq_forces_same_occupation
    (L:O.shape.LowerVertices≃Q.shape.LowerVertices)(U:O.shape.UpperVertices≃Q.shape.UpperVertices)
    (HL:∀i,(O.forestSeed (rankParameters P)).lowerRoot i=(Q.forestSeed (rankParameters P)).lowerRoot (L i))
    (HU:∀j,(O.forestSeed (rankParameters P)).upperRoot j=(Q.forestSeed (rankParameters P)).upperRoot (U j)):
    O=Q:=by
  have LR:O.colors⊆Q.colors:=seed_spectra_inclusion_implies_occupation P O Q
    (fun i=>⟨L i,HL i⟩) (fun j=>⟨U j,HU j⟩)
  have RL:Q.colors⊆O.colors:=seed_spectra_inclusion_implies_occupation P Q O
    (fun i=>⟨L.symm i,by simpa only [Equiv.apply_symm_apply] using (HL (L.symm i)).symm⟩)
    (fun j=>⟨U.symm j,by simpa only [Equiv.apply_symm_apply] using (HU (U.symm j)).symm⟩)
  have E:O.colors=Q.colors:=Subset.antisymm LR RL
  rcases O with ⟨a,ha,ja⟩
  rcases Q with ⟨b,hb,jb⟩
  change a=b at E;subst b;rfl

#print axioms seed_spectra_eq_forces_same_occupation
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

