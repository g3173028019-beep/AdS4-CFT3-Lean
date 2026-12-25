import AdS4CFT3.TwistedABJMRankThreeFiveActiveDegeneracy
/-! # Exact oriented five-active shape, retaining its regular exterior and repeated root identity
The incidence proof of the previously verified Weyl degeneration
retains which exterior label is active. At exactly five active
labels, the active exterior duplicates an actual square root and
the opposite exterior row is entirely regular. These explicit
physical data feed the derivative and phase obstruction, without
assuming other rows are regular or matching the roots numerically. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
theorem generic_rank_three_five_active_oriented_shape
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:Fin 3→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (R:LimitRows (Y:=phaseFugacity θ) ξ η k τ)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (singular:∃i j,¬regularEdge (phaseFugacity θ) (ξ i) (η j))
    (C:(chiralActiveSet (phaseFugacity θ) ξ η).card=5):
    ∃(L:AlternatingSquareLabels 3)(e f:Fin 3)(l u:Bool),
      (univ\{L.x,L.y}:Finset (Fin 3))={e}∧
      (univ\{L.u,L.v}:Finset (Fin 3))={f}∧
      SquareValuePattern (orientDoublets (phaseFugacity θ) l u) (ξ L.x) (ξ L.y) (η L.u) (η L.v)∧
      (((ξ e=ξ L.x∨ξ e=ξ L.y)∧∀i,regularEdge (phaseFugacity θ) (ξ i) (η f))∨
       ((η f=η L.u∨η f=η L.v)∧∀j,regularEdge (phaseFugacity θ) (ξ e) (η j))):=by
  let Y:=phaseFugacity θ
  have ny:∀a,Y a≠0:=phaseFugacity_nonzero θ
  obtain ⟨Q⟩:=generic_rank_three_actual_chiral_square P A nt R nx nz singular
  obtain ⟨e,E⟩:=rank_three_pair_complement_singleton Q.L.lowerDistinct
  obtain ⟨f,F⟩:=rank_three_pair_complement_singleton Q.L.upperDistinct
  obtain ⟨l,u,pattern⟩:=Q.orient_square_pattern ny nx
  have M:=orientDoublets_balanced_monomial_only (generic_principal_balanced_monomial_only P A) l u
  let Y':=orientDoublets Y l u
  have Hny:∀a,Y' a≠0:=orientDoublets_nonzero ny l u
  have em:e∉({Q.L.x,Q.L.y}:Finset (Fin 3)):=by
    have T:e∈(univ\{Q.L.x,Q.L.y}:Finset (Fin 3)):=by rw [E];simp
    exact (mem_sdiff.mp T).2
  have fm:f∉({Q.L.u,Q.L.v}:Finset (Fin 3)):=by
    have T:f∈(univ\{Q.L.u,Q.L.v}:Finset (Fin 3)):=by rw [F];simp
    exact (mem_sdiff.mp T).2
  refine ⟨Q.L,e,f,l,u,E,F,pattern,?_⟩
  rcases Q.five_active_exterior_one_active E F C with ⟨xe,yf⟩|⟨yf,xe⟩
  · left
    obtain ⟨⟨j,N⟩,⟨h,D⟩⟩:=active_lower_row_zero_and_pole R ny nt nx nz xe
    have J:j≠f:=fun e=>yf ⟨.inl _,Or.inr (e ▸ N)⟩
    have K:h≠f:=fun e=>yf ⟨.inl _,Or.inl (e ▸ D)⟩
    have ne:j≠h:=fun e=>principal_zero_pole_separation P (nx _) ⟨N,e.symm ▸ D⟩
    have Z:(edgeNum Y' (ξ e) (η Q.L.u)=0∧edgeDen Y' (ξ e) (η Q.L.v)=0)∨
        (edgeNum Y' (ξ e) (η Q.L.v)=0∧edgeDen Y' (ξ e) (η Q.L.u)=0):=by
      simp only [Y',orientDoublets_edgeNum,orientDoublets_edgeDen]
      rcases rank_three_pair_complement_cases F j with rfl|rfl|T
      · rcases rank_three_pair_complement_cases F h with T|rfl|T
        · exact False.elim (ne T.symm)
        · exact Or.inl ⟨N,D⟩
        · exact False.elim (K T)
      · rcases rank_three_pair_complement_cases F h with rfl|T|T
        · exact Or.inr ⟨N,D⟩
        · exact False.elim (ne T.symm)
        · exact False.elim (K T)
      · exact False.elim (J T)
    have Dup:=attached_lower_only_square_duplicate Hny (nz _) (nz _) M pattern Z
    refine ⟨Dup,?_⟩
    intro i
    exact ⟨fun H=>yf ⟨.inl i,Or.inr H⟩,fun H=>yf ⟨.inl i,Or.inl H⟩⟩
  · right
    obtain ⟨⟨i,N⟩,⟨h,D⟩⟩:=active_upper_row_zero_and_pole R ny nt nx nz yf
    have J:i≠e:=fun t=>xe ⟨.inr _,Or.inl (t ▸ N)⟩
    have K:h≠e:=fun t=>xe ⟨.inr _,Or.inr (t ▸ D)⟩
    have ne:i≠h:=fun t=>principal_zero_pole_separation P (nx i) ⟨N,t.symm ▸ D⟩
    have Z:(edgeNum Y' (ξ Q.L.x) (η f)=0∧edgeDen Y' (ξ Q.L.y) (η f)=0)∨
        (edgeNum Y' (ξ Q.L.y) (η f)=0∧edgeDen Y' (ξ Q.L.x) (η f)=0):=by
      simp only [Y',orientDoublets_edgeNum,orientDoublets_edgeDen]
      rcases rank_three_pair_complement_cases E i with rfl|rfl|T
      · rcases rank_three_pair_complement_cases E h with T|rfl|T
        · exact False.elim (ne T.symm)
        · exact Or.inl ⟨N,D⟩
        · exact False.elim (K T)
      · rcases rank_three_pair_complement_cases E h with rfl|T|T
        · exact Or.inr ⟨N,D⟩
        · exact False.elim (ne T.symm)
        · exact False.elim (K T)
      · exact False.elim (J T)
    have Dup:=attached_upper_only_square_duplicate Hny (nx _) (nx _) M pattern Z
    refine ⟨Dup,?_⟩
    intro j
    exact ⟨fun H=>xe ⟨.inr j,Or.inl H⟩,fun H=>xe ⟨.inr j,Or.inr H⟩⟩


#print axioms generic_rank_three_five_active_oriented_shape
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
