import AdS4CFT3.TwistedABJMClosedSquareResidueLimits
/-! # Individual true finite row limits beside a singular cluster
Even when other Bethe rows become singular, any fixed row
whose own complete set of matter edges remains regular has
its actual Chern-Simons matter product converging to one.
This yields genuine equations on the regular exterior labels
of a finite chiral cluster without assigning a value to its
internal divergent matter factors. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset
variable {N:ℕ}{ι:Type*}{F:Filter ι}[NeBot F]

theorem true_finite_regular_lower_row_limit(k:ℕ)(τ:ℂ)(Y:ι→Flavors)(x y:ι→Fin N→ℂ)
    (Y₀:Flavors)(ξ η:Fin N→ℂ)(i:Fin N)
    (HY:Tendsto Y F (𝓝 Y₀))
    (NX:Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (nx:ξ i≠0)(R:∀j,regularEdge Y₀ (ξ i) (η j))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    lowRow k Y₀ ξ η i=1:=by
  have E:Tendsto (fun t=>∏j:Fin N,matter (Y t) (y t j/x t i)) F
      (𝓝 (∏j:Fin N,matter Y₀ (η j/ξ i))):=
    tendsto_finsetProd univ (fun j _=>moving_square_exterior_matter_tendsto Y _ _ Y₀ _ _ HY NX (NZ j) nx (R j))
  have L:Tendsto (fun t=>lowRow k (Y t) (x t) (y t) i) F (𝓝 (lowRow k Y₀ ξ η i)):=(NX.pow k).mul E
  exact tendsto_nhds_unique L (tendsto_const_nhds.congr' (S.mono (fun t h=>(h.1 i).symm)))

theorem true_finite_regular_upper_row_limit(k:ℕ)(τ:ℂ)(Y:ι→Flavors)(x y:ι→Fin N→ℂ)
    (Y₀:Flavors)(ξ η:Fin N→ℂ)(j:Fin N)
    (HY:Tendsto Y F (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (nx:∀i,ξ i≠0)(R:∀i,regularEdge Y₀ (ξ i) (η j))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    highRow k τ Y₀ ξ η j=1:=by
  have E:Tendsto (fun t=>∏i:Fin N,matter (Y t) (y t j/x t i)) F
      (𝓝 (∏i:Fin N,matter Y₀ (η j/ξ i))):=
    tendsto_finsetProd univ (fun i _=>moving_square_exterior_matter_tendsto Y _ _ Y₀ _ _ HY (NX i) NZ (nx i) (R i))
  have L:Tendsto (fun t=>highRow k τ (Y t) (x t) (y t) j) F (𝓝 (highRow k τ Y₀ ξ η j)):=
    tendsto_const_nhds.mul ((NZ.pow k).mul E)
  exact tendsto_nhds_unique L (tendsto_const_nhds.congr' (S.mono (fun t h=>(h.2 j).symm)))

#print axioms true_finite_regular_lower_row_limit
#print axioms true_finite_regular_upper_row_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
