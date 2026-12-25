import AdS4CFT3.TwistedABJMForestOccupations
/-! # Two explicit opposite-node long-chain occupancy families
At rank N>1, a length N−1 left-excess chain plus an isolated
upper spectator, and the opposite right-excess chain plus
isolated lower spectator, are two different two-component
species choices. The k² independent roots in each give a
2k²-label injection into the common balanced forest occupations.
This is a combinatorial statement; its physical realization
uses the separate forest germ and orbit separation theorems. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset

variable {N k:ℕ}

def longSpecies (N:ℕ)(H:0<N)(e:Excess):Species N:=
  (e,⟨N-1,by omega⟩)
def isolatedSpecies(N:ℕ)(H:0<N)(e:Excess):Species N:=
  (e,⟨0,H⟩)

def leftLongColors (H:0<N)(r s:Fin k):Occupation N k:=
  {(longSpecies N H .left,r),(isolatedSpecies N H .right,s)}
def rightLongColors (H:0<N)(r s:Fin k):Occupation N k:=
  {(longSpecies N H .right,r),(isolatedSpecies N H .left,s)}

theorem left_long_rank (H:0<N)(r s:Fin k):
    rankLower (leftLongColors H r s)=N∧rankUpper (leftLongColors H r s)=N:=by
  have E:(longSpecies N H .left,r)≠(isolatedSpecies N H .right,s):=by
    intro E;have H:=congrArg (fun e:ColorSpecies N k=>e.1.1) E;cases H
  constructor
  · simp [rankLower,leftLongColors,E,longSpecies,isolatedSpecies,speciesLower];omega
  · simp [rankUpper,leftLongColors,E,longSpecies,isolatedSpecies,speciesUpper];omega

theorem right_long_rank (H:0<N)(r s:Fin k):
    rankLower (rightLongColors H r s)=N∧rankUpper (rightLongColors H r s)=N:=by
  have E:(longSpecies N H .right,r)≠(isolatedSpecies N H .left,s):=by
    intro E;have H:=congrArg (fun e:ColorSpecies N k=>e.1.1) E;cases H
  constructor
  · simp [rankLower,rightLongColors,E,longSpecies,isolatedSpecies,speciesLower];omega
  · simp [rankUpper,rightLongColors,E,longSpecies,isolatedSpecies,speciesUpper];omega

def leftLongOccupation(H:0<N)(r s:Fin k):BalancedOccupation N k:=
  ⟨leftLongColors H r s,(left_long_rank H r s).1,(left_long_rank H r s).2⟩
def rightLongOccupation(H:0<N)(r s:Fin k):BalancedOccupation N k:=
  ⟨rightLongColors H r s,(right_long_rank H r s).1,(right_long_rank H r s).2⟩

theorem left_long_labels_injective(H:0<N):
    Function.Injective (fun p:Fin k×Fin k=>leftLongOccupation H p.1 p.2):=by
  rintro ⟨r,s⟩ ⟨u,v⟩ E
  have Q:=congrArg BalancedOccupation.colors E
  change leftLongColors H r s=leftLongColors H u v at Q
  have A:(longSpecies N H .left,r)∈leftLongColors H u v:=by rw [←Q];simp [leftLongColors]
  have B:(isolatedSpecies N H .right,s)∈leftLongColors H u v:=by rw [←Q];simp [leftLongColors]
  simp only [leftLongColors,mem_insert,mem_singleton,Prod.mk.injEq] at A B
  have X:r=u:=A.elim (fun h=>h.2) (fun h=>False.elim (by have E:=congrArg Prod.fst h.1;cases E))
  have Y:s=v:=B.elim (fun h=>False.elim (by have E:=congrArg Prod.fst h.1;cases E)) (fun h=>h.2)
  exact Prod.ext X Y

theorem right_long_labels_injective(H:0<N):
    Function.Injective (fun p:Fin k×Fin k=>rightLongOccupation H p.1 p.2):=by
  rintro ⟨r,s⟩ ⟨u,v⟩ E
  have Q:=congrArg BalancedOccupation.colors E
  change rightLongColors H r s=rightLongColors H u v at Q
  have A:(longSpecies N H .right,r)∈rightLongColors H u v:=by rw [←Q];simp [rightLongColors]
  have B:(isolatedSpecies N H .left,s)∈rightLongColors H u v:=by rw [←Q];simp [rightLongColors]
  simp only [rightLongColors,mem_insert,mem_singleton,Prod.mk.injEq] at A B
  have X:r=u:=A.elim (fun h=>h.2) (fun h=>False.elim (by have E:=congrArg Prod.fst h.1;cases E))
  have Y:s=v:=B.elim (fun h=>False.elim (by have E:=congrArg Prod.fst h.1;cases E)) (fun h=>h.2)
  exact Prod.ext X Y

theorem opposite_long_species_distinct (H:1<N)(r s u v:Fin k):
    leftLongOccupation (by omega:0<N) r s≠rightLongOccupation (by omega:0<N) u v:=by
  intro Z
  have E:=congrArg BalancedOccupation.colors Z
  change leftLongColors _ r s=rightLongColors _ u v at E
  have A:(longSpecies N (by omega) .left,r)∈rightLongColors (by omega:0<N) u v:=by
    rw [←E];simp [leftLongColors]
  simp only [rightLongColors,mem_insert,mem_singleton,Prod.mk.injEq] at A
  rcases A with a|a
  · have B:=congrArg Prod.fst a.1
    cases B
  · have B:=congrArg (fun s:Species N=>s.2.val) a.1
    simp [longSpecies,isolatedSpecies] at B
    omega

def bothLongOccupations(H:1<N):((Fin k×Fin k)⊕(Fin k×Fin k))→BalancedOccupation N k:=
  Sum.elim (fun r=>leftLongOccupation (by omega) r.1 r.2)
    (fun r=>rightLongOccupation (by omega) r.1 r.2)

theorem both_long_occupations_injective(H:1<N):
    Function.Injective (bothLongOccupations (k:=k) H):=by
  intro p q E
  rcases p with p|p <;>rcases q with q|q
  · exact congrArg Sum.inl (left_long_labels_injective (by omega) E)
  · exact False.elim (opposite_long_species_distinct H _ _ _ _ E)
  · exact False.elim (opposite_long_species_distinct H _ _ _ _ E.symm)
  · exact congrArg Sum.inr (right_long_labels_injective (by omega) E)

theorem both_long_label_card:Fintype.card ((Fin k×Fin k)⊕(Fin k×Fin k))=2*k^2:=by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

#print axioms both_long_occupations_injective
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

