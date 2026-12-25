import AdS4CFT3.TwistedABJMSquareAttachedVertexDegeneracy
import AdS4CFT3.TwistedABJMRankThreeGenericRegularBranchDichotomy
/-! # Five active rank-three chiral labels require a same-node collision
For a true finite nonzero singular rank-three limit in generic
principal angles, a directed four-flavor square is present.
If exactly five gauge labels are chiral-active, exactly one of
the two exterior labels is active. Since the other exterior
label is inactive, the active one can only connect to the two
opposite square vertices. Its finite row needs both a zero and
a pole; principal zero/pole separation makes these two
different vertices. The exact cross-flavor monomial obstruction
then forces it to have the same holonomy as an existing
same-node square vertex. Thus five-active limits necessarily
contain a Weyl degeneracy. Six-active overlapping components
remain a separate physical case. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem orientDoublets_edgeNum(Y:Flavors)(l u:Bool)(x y:ℂ):
    edgeNum (orientDoublets Y l u) x y=edgeNum Y x y:=by
  cases l<;>cases u<;>simp [orientDoublets,edgeNum,mul_comm]
theorem orientDoublets_edgeDen(Y:Flavors)(l u:Bool)(x y:ℂ):
    edgeDen (orientDoublets Y l u) x y=edgeDen Y x y:=by
  cases l<;>cases u<;>simp [orientDoublets,edgeDen,mul_comm]

theorem ActualFourFlavorSquare.orient_square_pattern {Y:Flavors}{ξ η:Fin 3→ℂ}
    (Q:ActualFourFlavorSquare Y ξ η)(ny:∀a,Y a≠0)(nx:∀i,ξ i≠0):
    ∃l u:Bool,SquareValuePattern (orientDoublets Y l u) (ξ Q.L.x) (ξ Q.L.y) (η Q.L.u) (η Q.L.v):=by
  obtain ⟨l,u,A,B,C,D⟩:=Q.orient_ratio_values ny nx
  have N:=orientDoublets_nonzero ny l u
  refine ⟨l,u,⟨?_,?_,(div_eq_iff (nx Q.L.y)).mp C,(div_eq_iff (nx Q.L.x)).mp D⟩⟩
  · have E:η Q.L.u=(orientDoublets Y l u 2)⁻¹*ξ Q.L.x:=(div_eq_iff (nx Q.L.x)).mp A
    rw [E];field_simp [N 2]
  · have E:η Q.L.v=(orientDoublets Y l u 3)⁻¹*ξ Q.L.y:=(div_eq_iff (nx Q.L.y)).mp B
    rw [E];field_simp [N 3]

theorem rank_three_pair_complement_cases {i j h:Fin 3}
    (E:(univ\{i,j}:Finset (Fin 3))={h})(a:Fin 3):a=i∨a=j∨a=h:=by
  by_cases H:a∈({i,j}:Finset (Fin 3))
  · have D:a=i∨a=j:=by simpa using H
    exact D.elim Or.inl (fun e=>Or.inr (Or.inl e))
  · have D:a∈(univ\{i,j}:Finset (Fin 3)):=mem_sdiff.mpr ⟨mem_univ _,H⟩
    rw [E] at D
    exact Or.inr (Or.inr (mem_singleton.mp D))

theorem ActualFourFlavorSquare.five_active_exterior_one_active
    {Y:Flavors}{ξ η:Fin 3→ℂ}(Q:ActualFourFlavorSquare Y ξ η)
    {e f:Fin 3}(E:(univ\{Q.L.x,Q.L.y}:Finset (Fin 3))={e})
    (F:(univ\{Q.L.u,Q.L.v}:Finset (Fin 3))={f})
    (C:(chiralActiveSet Y ξ η).card=5):
    (activeChiralVertex Y ξ η (.inl e)∧¬activeChiralVertex Y ξ η (.inr f))∨
    (activeChiralVertex Y ξ η (.inr f)∧¬activeChiralVertex Y ξ η (.inl e)):=by
  have both:¬(activeChiralVertex Y ξ η (.inl e)∧activeChiralVertex Y ξ η (.inr f)):=by
    intro H
    have Eq:chiralActiveSet Y ξ η=univ:=by
      apply eq_univ_of_forall
      rintro (i|j)
      · rcases rank_three_pair_complement_cases E i with rfl|rfl|rfl
        · exact Q.vertices_active (by simp [ActualFourFlavorSquare.vertices])
        · exact Q.vertices_active (by simp [ActualFourFlavorSquare.vertices])
        · exact mem_chiralActiveSet.mpr H.1
      · rcases rank_three_pair_complement_cases F j with rfl|rfl|rfl
        · exact Q.vertices_active (by simp [ActualFourFlavorSquare.vertices])
        · exact Q.vertices_active (by simp [ActualFourFlavorSquare.vertices])
        · exact mem_chiralActiveSet.mpr H.2
    rw [Eq,card_univ,Fintype.card_sum,Fintype.card_fin] at C
    omega
  have neither:¬(¬activeChiralVertex Y ξ η (.inl e)∧¬activeChiralVertex Y ξ η (.inr f)):=by
    intro H
    have Sub:chiralActiveSet Y ξ η⊆Q.vertices:=by
      rintro (i|j) hi
      · rcases rank_three_pair_complement_cases E i with rfl|rfl|rfl
        · simp [ActualFourFlavorSquare.vertices]
        · simp [ActualFourFlavorSquare.vertices]
        · exact False.elim (H.1 (mem_chiralActiveSet.mp hi))
      · rcases rank_three_pair_complement_cases F j with rfl|rfl|rfl
        · simp [ActualFourFlavorSquare.vertices]
        · simp [ActualFourFlavorSquare.vertices]
        · exact False.elim (H.2 (mem_chiralActiveSet.mp hi))
    have T:=card_le_card Sub
    rw [C,Q.vertices_card] at T;omega
  tauto

theorem active_lower_row_zero_and_pole {J:Type*}[Fintype J][DecidableEq J]
    {Y:Flavors}{ξ η:J→ℂ}{k:ℕ}{τ:ℂ}
    (R:LimitRows (Y:=Y) ξ η k τ)(ny:∀a,Y a≠0)(nt:τ≠0)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    {i:J}(H:activeChiralVertex Y ξ η (.inl i)):
    (∃j,edgeNum Y (ξ i) (η j)=0)∧∃j,edgeDen Y (ξ i) (η j)=0:=by
  have L:=(finite_row_has_chiral_zero_iff_pole R ny nt nx nz).1 i
  obtain ⟨w,E⟩:=H
  rcases w with j|j
  · exact E.elim False.elim False.elim
  · rcases E with E|E
    · exact ⟨⟨j,E⟩,L.mp ⟨j,E⟩⟩
    · exact ⟨L.mpr ⟨j,E⟩,⟨j,E⟩⟩

theorem active_upper_row_zero_and_pole {J:Type*}[Fintype J][DecidableEq J]
    {Y:Flavors}{ξ η:J→ℂ}{k:ℕ}{τ:ℂ}
    (R:LimitRows (Y:=Y) ξ η k τ)(ny:∀a,Y a≠0)(nt:τ≠0)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    {j:J}(H:activeChiralVertex Y ξ η (.inr j)):
    (∃i,edgeNum Y (ξ i) (η j)=0)∧∃i,edgeDen Y (ξ i) (η j)=0:=by
  have L:=(finite_row_has_chiral_zero_iff_pole R ny nt nx nz).2 j
  obtain ⟨w,E⟩:=H
  rcases w with i|i
  · rcases E with E|E
    · exact ⟨L.mpr ⟨i,E⟩,⟨i,E⟩⟩
    · exact ⟨⟨i,E⟩,L.mp ⟨i,E⟩⟩
  · exact E.elim False.elim False.elim

theorem generic_principal_rank_three_five_active_Weyl_degenerate
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:Fin 3→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (R:LimitRows (Y:=phaseFugacity θ) ξ η k τ)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (singular:∃i j,¬regularEdge (phaseFugacity θ) (ξ i) (η j))
    (C:(chiralActiveSet (phaseFugacity θ) ξ η).card=5):
    ¬Function.Injective ξ∨¬Function.Injective η:=by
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
    intro inj
    apply em
    simpa using Dup.elim (fun h=>Or.inl (inj h)) (fun h=>Or.inr (inj h))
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
    intro inj
    apply fm
    simpa using Dup.elim (fun h=>Or.inl (inj h)) (fun h=>Or.inr (inj h))

#print axioms generic_principal_rank_three_five_active_Weyl_degenerate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
