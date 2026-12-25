import AdS4CFT3.TwistedABJMRankThreeSquareExterior
import AdS4CFT3.TwistedABJMFiniteRegularRowLimit
/-! # Complete necessary exterior equations for a rank-three isolated square
For an actual finite principal rank-three family approaching one
isolated alternating square, the two remaining gauge labels have
a matter-regular mutual link and genuine limiting original rows.
Their ratio has fixed k-th power by the global Cartan relation.
The two independent cyclic constraints use only the four true
exterior factors. This supplies a finite-dimensional reduction
of the first higher-rank isolated cyclic collision mechanism,
without treating non-isolated collisions as already excluded. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset

variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem actual_rank_three_isolated_square_exterior
    (L:AlternatingSquareLabels 3)(k:ℕ)(τ:ℂ)(nt:τ≠0)
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ){θ:Angles}(P:principalAngles θ)
    (ξ η:Fin 3→ℂ)(H:L.IsolatedBoundary (phaseFugacity θ) ξ η)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    ∃e f:Fin 3,
      (univ\{L.x,L.y}:Finset (Fin 3))={e}∧(univ\{L.u,L.v}:Finset (Fin 3))={f}∧
      (∀j:Fin 3,regularEdge (phaseFugacity θ) (ξ e) (η j))∧
      (∀i:Fin 3,regularEdge (phaseFugacity θ) (ξ i) (η f))∧
      lowRow k (phaseFugacity θ) ξ η e=1∧highRow k τ (phaseFugacity θ) ξ η f=1∧
      τ^3*(phaseFugacity θ 0*phaseFugacity θ 1)^k*(η f/ξ e)^k=1∧
      L.exteriorA k (phaseFugacity θ) ξ η*L.exteriorB k (phaseFugacity θ) ξ η=
        L.exteriorC k τ (phaseFugacity θ) ξ η*L.exteriorD k τ (phaseFugacity θ) ξ η∧
      L.exteriorC k τ (phaseFugacity θ) ξ η-L.exteriorB k (phaseFugacity θ) ξ η=
        squareFlavorK (phaseFugacity θ)*L.exteriorB k (phaseFugacity θ) ξ η*
          (L.exteriorA k (phaseFugacity θ) ξ η-L.exteriorC k τ (phaseFugacity θ) ξ η):=by
  obtain ⟨e,E⟩:=rank_three_pair_complement_singleton L.lowerDistinct
  obtain ⟨f,G⟩:=rank_three_pair_complement_singleton L.upperDistinct
  have Rows:=true_finite_limit_rows k τ Y HY x y ξ η NX NZ S R
  obtain ⟨A,C⟩:=rank_three_exterior_all_regular L P nt H Rows E G
  have a:=true_finite_regular_lower_row_limit k τ Y x y (phaseFugacity θ) ξ η e HY (NX e) NZ (H.nx e) A S
  have c:=true_finite_regular_upper_row_limit k τ Y x y (phaseFugacity θ) ξ η f HY NX (NZ f) H.nx C S
  have T:=true_finite_limit_cartan_det k τ Y x y ξ η NX NZ S
  rw [Fintype.card_fin] at T
  have D:=rank_three_exterior_ratio_power L (phaseFugacity_nonzero θ) H E G T
  have Lc:=L.actual_principal_isolated_square_exterior_limit k τ Y x y P ξ η H HY NX NZ B R S
  exact ⟨e,f,E,G,A,C,a,c,D,Lc⟩

#print axioms actual_rank_three_isolated_square_exterior
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
