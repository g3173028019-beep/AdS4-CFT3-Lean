import AdS4CFT3.TwistedABJMPrincipalSquareExteriorConstraints
import AdS4CFT3.TwistedABJMFiniteCollisionRows
/-! # Rank-three isolated chiral square leaves one exterior pair
At rank three a four-vertex alternating square leaves exactly
one lower and one upper label. All their edges to the square
are regular by isolation. The finite row zero/pole equivalence
and principal zero/pole separation imply that their mutual edge
is regular as well. Thus both outside rows have genuine finite
limits. Exact full Cartan product conservation fixes the
k-th power of their ratio, reducing the remaining isolated
square compatibility problem to a finite product branch. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset

theorem rank_three_pair_complement_singleton {i j:Fin 3}(ne:i≠j):
    ∃h:Fin 3,(univ\{i,j}:Finset (Fin 3))={h}:=by
  have C:(univ\{i,j}:Finset (Fin 3)).card=1:=by
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,card_pair ne]
  exact card_eq_one.mp C

theorem rank_three_product_split(f:Fin 3→ℂ){i j h:Fin 3}(ne:i≠j)
    (C:(univ\{i,j}:Finset (Fin 3))={h}):
    (∏m:Fin 3,f m)=f i*f j*f h:=by
  rw [square_split_product f ne,squareExteriorProduct,C,prod_singleton]

theorem rank_three_exterior_all_regular
    (L:AlternatingSquareLabels 3){θ:Angles}(P:principalAngles θ)
    {k:ℕ}{τ:ℂ}(nt:τ≠0){ξ η:Fin 3→ℂ}
    (H:L.IsolatedBoundary (phaseFugacity θ) ξ η)
    (R:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    {e f:Fin 3}(E:(univ\{L.x,L.y}:Finset (Fin 3))={e})
    (F:(univ\{L.u,L.v}:Finset (Fin 3))={f}):
    (∀j:Fin 3,regularEdge (phaseFugacity θ) (ξ e) (η j))∧
      (∀i:Fin 3,regularEdge (phaseFugacity θ) (ξ i) (η f)):=by
  let Y:=phaseFugacity θ
  have em:e∈(univ\{L.x,L.y}:Finset (Fin 3)):=by rw [E];simp
  have fm:f∈(univ\{L.u,L.v}:Finset (Fin 3)):=by rw [F];simp
  have cA:=H.exteriorA f fm
  have cB:=H.exteriorB f fm
  have cC:=H.exteriorC e em
  have cD:=H.exteriorD e em
  have splitU(j:Fin 3):j=L.u∨j=L.v∨j=f:=by
    by_cases h:j∈({L.u,L.v}:Finset (Fin 3))
    · have Q:j=L.u∨j=L.v:=by simpa using h
      exact Q.elim Or.inl (fun a=>Or.inr (Or.inl a))
    · have Q:j∈(univ\{L.u,L.v}:Finset (Fin 3)):=mem_sdiff.mpr ⟨mem_univ _,h⟩
      rw [F] at Q
      exact Or.inr (Or.inr (mem_singleton.mp Q))
  have splitL(i:Fin 3):i=L.x∨i=L.y∨i=e:=by
    by_cases h:i∈({L.x,L.y}:Finset (Fin 3))
    · have Q:i=L.x∨i=L.y:=by simpa using h
      exact Q.elim Or.inl (fun a=>Or.inr (Or.inl a))
    · have Q:i∈(univ\{L.x,L.y}:Finset (Fin 3)):=mem_sdiff.mpr ⟨mem_univ _,h⟩
      rw [E] at Q
      exact Or.inr (Or.inr (mem_singleton.mp Q))
  have Z:regularEdge Y (ξ e) (η f):=by
    have I:¬(edgeNum Y (ξ e) (η f)=0∧edgeDen Y (ξ e) (η f)=0):=
      principal_zero_pole_separation P (H.nx e)
    have T:edgeNum Y (ξ e) (η f)=0↔edgeDen Y (ξ e) (η f)=0:=by
      have Lrow:=(finite_row_has_chiral_zero_iff_pole R (phaseFugacity_nonzero θ) nt H.nx H.ny).1 e
      constructor
      · intro N
        obtain ⟨j,D⟩:=Lrow.mp ⟨f,N⟩
        rcases splitU j with rfl|rfl|rfl
        · exact False.elim (cC.2 D)
        · exact False.elim (cD.2 D)
        · exact D
      · intro D
        obtain ⟨j,N⟩:=Lrow.mpr ⟨f,D⟩
        rcases splitU j with rfl|rfl|rfl
        · exact False.elim (cC.1 N)
        · exact False.elim (cD.1 N)
        · exact N
    exact ⟨fun h=>I ⟨h,T.mp h⟩,fun h=>I ⟨T.mpr h,h⟩⟩
  constructor
  · intro j;rcases splitU j with rfl|rfl|rfl
    · exact cC
    · exact cD
    · exact Z
  · intro i;rcases splitL i with rfl|rfl|rfl
    · exact cA
    · exact cB
    · exact Z

theorem rank_three_exterior_ratio_power
    (L:AlternatingSquareLabels 3){Y:Flavors}{k:ℕ}{τ:ℂ}{ξ η:Fin 3→ℂ}
    (ny:∀a,Y a≠0)(H:L.IsolatedBoundary Y ξ η)
    {e f:Fin 3}(E:(univ\{L.x,L.y}:Finset (Fin 3))={e})
    (F:(univ\{L.u,L.v}:Finset (Fin 3))={f})
    (T:(∏i:Fin 3,ξ i)^k=τ^3*(∏j:Fin 3,η j)^k):
    τ^3*(Y 0*Y 1)^k*(η f/ξ e)^k=1:=by
  obtain ⟨A,B,C,D⟩:=L.isolated_boundary_ratio_values ny H
  have CU:η L.u=Y 0*ξ L.y:=by
    have Z:η L.u=Y 0*ξ L.y:=(div_eq_iff (H.nx _)).mp C
    exact Z
  have DV:η L.v=Y 1*ξ L.x:=(div_eq_iff (H.nx _)).mp D
  have P:η L.u*η L.v=(Y 0*Y 1)*(ξ L.x*ξ L.y):=by rw [CU,DV];ring
  rw [rank_three_product_split ξ L.lowerDistinct E,rank_three_product_split η L.upperDistinct F,P] at T
  have U:((ξ L.x*ξ L.y)^k)*(ξ e)^k=((ξ L.x*ξ L.y)^k)*(τ^3*(Y 0*Y 1)^k*(η f)^k):=by
    simp only [mul_pow] at T ⊢
    linear_combination T
  have Z:=mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero (H.nx _) (H.nx _))) U
  rw [div_pow,←mul_div_assoc,←Z]
  exact div_self (pow_ne_zero _ (H.nx e))

#print axioms rank_three_exterior_all_regular
#print axioms rank_three_exterior_ratio_power
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
