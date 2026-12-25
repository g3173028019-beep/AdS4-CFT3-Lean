import AdS4CFT3.TwistedABJMClosedSquareActualRows
import AdS4CFT3.TwistedABJMClosedSquareResidueLimits
/-! # Isolated physical alternating-square boundary data
At a finite nonzero spectrum the four selected internal defects
vanish, while the three other letters on each internal edge
and every edge to an exterior label are regular. These are
explicit local hypotheses (not a classification of all
singular configurations). The true compressed row coefficients
then have finite limits and are nonzero at the boundary. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {N:ℕ}
namespace AlternatingSquareLabels
variable (L:AlternatingSquareLabels N)

structure IsolatedBoundary(Y:Flavors)(x y:Fin N→ℂ):Prop where
  nx:∀i,x i≠0
  ny:∀j,y j≠0
  zeroA:L.a Y x y=0
  zeroB:L.b Y x y=0
  zeroC:L.c Y x y=0
  zeroD:L.d Y x y=0
  otherA:∀a:Fin 4,a≠2→letterDefect Y (y L.u/x L.x) a≠0
  otherB:∀a:Fin 4,a≠3→letterDefect Y (y L.v/x L.y) a≠0
  otherC:∀a:Fin 4,a≠0→letterDefect Y (y L.u/x L.y) a≠0
  otherD:∀a:Fin 4,a≠1→letterDefect Y (y L.v/x L.x) a≠0
  exteriorA:∀j∈(univ\{L.u,L.v}),regularEdge Y (x L.x) (y j)
  exteriorB:∀j∈(univ\{L.u,L.v}),regularEdge Y (x L.y) (y j)
  exteriorC:∀i∈(univ\{L.x,L.y}),regularEdge Y (x i) (y L.u)
  exteriorD:∀i∈(univ\{L.x,L.y}),regularEdge Y (x i) (y L.v)

theorem lowerA_boundary_nonzero {Y:Flavors}{x y:Fin N→ℂ}
    (ny:∀a,Y a≠0)(H:L.IsolatedBoundary Y x y)(k:ℕ):
    L.lowerA k Y x y≠0:=by
  unfold lowerA squareExteriorProduct
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (H.nx _))
    (square_residueA_nonzero _ _ H.otherA)) (square_residueD_nonzero _ _ H.otherD))
    (prod_ne_zero_iff.mpr (fun j h=>by
      rw [←homogeneousLink_is_actual Y (H.nx L.x)]
      exact regular_link_nonzero ny (H.exteriorA j h)))

theorem lowerB_boundary_nonzero {Y:Flavors}{x y:Fin N→ℂ}
    (ny:∀a,Y a≠0)(H:L.IsolatedBoundary Y x y)(k:ℕ):
    L.lowerB k Y x y≠0:=by
  unfold lowerB squareExteriorProduct
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (H.nx _))
    (square_residueC_nonzero _ _ H.otherC)) (square_residueB_nonzero _ _ H.otherB))
    (prod_ne_zero_iff.mpr (fun j h=>by
      rw [←homogeneousLink_is_actual Y (H.nx L.y)]
      exact regular_link_nonzero ny (H.exteriorB j h)))

theorem upperC_boundary_nonzero {Y:Flavors}{x y:Fin N→ℂ}{τ:ℂ}
    (nt:τ≠0)(ny:∀a,Y a≠0)(H:L.IsolatedBoundary Y x y)(k:ℕ):
    L.upperC k τ Y x y≠0:=by
  unfold upperC squareExteriorProduct
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero nt (pow_ne_zero _ (H.ny _)))
    (square_residueA_nonzero _ _ H.otherA)) (square_residueC_nonzero _ _ H.otherC))
    (prod_ne_zero_iff.mpr (fun i h=>by
      rw [←homogeneousLink_is_actual Y (H.nx i)]
      exact regular_link_nonzero ny (H.exteriorC i h)))

theorem upperD_boundary_nonzero {Y:Flavors}{x y:Fin N→ℂ}{τ:ℂ}
    (nt:τ≠0)(ny:∀a,Y a≠0)(H:L.IsolatedBoundary Y x y)(k:ℕ):
    L.upperD k τ Y x y≠0:=by
  unfold upperD squareExteriorProduct
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero nt (pow_ne_zero _ (H.ny _)))
    (square_residueD_nonzero _ _ H.otherD)) (square_residueB_nonzero _ _ H.otherB))
    (prod_ne_zero_iff.mpr (fun i h=>by
      rw [←homogeneousLink_is_actual Y (H.nx i)]
      exact regular_link_nonzero ny (H.exteriorD i h)))

variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem lowerA_boundary_tendsto(k:ℕ)(Y:ι→Flavors)(x y:ι→Fin N→ℂ)
    (Y₀:Flavors)(ξ η:Fin N→ℂ)(ny:∀a,Y₀ a≠0)(H:L.IsolatedBoundary Y₀ ξ η)
    (HY:Tendsto Y F (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j))):
    Tendsto (fun t=>L.lowerA k (Y t) (x t) (y t)) F (𝓝 (L.lowerA k Y₀ ξ η)):=by
  have A:=moving_square_residueA_tendsto Y _ Y₀ _ ny HY ((NZ L.u).div (NX L.x) (H.nx _)) H.otherA
  have D:=moving_square_residueD_tendsto Y _ Y₀ _ ny HY ((NZ L.v).div (NX L.x) (H.nx _)) H.otherD
  have E:Tendsto (fun t=>squareExteriorProduct (fun j=>matter (Y t) (y t j/x t L.x)) L.u L.v) F
      (𝓝 (squareExteriorProduct (fun j=>matter Y₀ (η j/ξ L.x)) L.u L.v)):=
    tendsto_finsetProd _ (fun j h=>moving_square_exterior_matter_tendsto Y _ _ Y₀ _ _ HY (NX L.x) (NZ j)
      (H.nx _) (H.exteriorA j h))
  exact (((NX L.x).pow k).mul A |>.mul D).mul E

theorem lowerB_boundary_tendsto(k:ℕ)(Y:ι→Flavors)(x y:ι→Fin N→ℂ)
    (Y₀:Flavors)(ξ η:Fin N→ℂ)(ny:∀a,Y₀ a≠0)(H:L.IsolatedBoundary Y₀ ξ η)
    (HY:Tendsto Y F (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j))):
    Tendsto (fun t=>L.lowerB k (Y t) (x t) (y t)) F (𝓝 (L.lowerB k Y₀ ξ η)):=by
  have C:=moving_square_residueC_tendsto Y _ Y₀ _ ny HY ((NZ L.u).div (NX L.y) (H.nx _)) H.otherC
  have B:=moving_square_residueB_tendsto Y _ Y₀ _ ny HY ((NZ L.v).div (NX L.y) (H.nx _)) H.otherB
  have E:Tendsto (fun t=>squareExteriorProduct (fun j=>matter (Y t) (y t j/x t L.y)) L.u L.v) F
      (𝓝 (squareExteriorProduct (fun j=>matter Y₀ (η j/ξ L.y)) L.u L.v)):=
    tendsto_finsetProd _ (fun j h=>moving_square_exterior_matter_tendsto Y _ _ Y₀ _ _ HY (NX L.y) (NZ j)
      (H.nx _) (H.exteriorB j h))
  exact (((NX L.y).pow k).mul C |>.mul B).mul E

theorem upperC_boundary_tendsto(k:ℕ)(τ:ℂ)(Y:ι→Flavors)(x y:ι→Fin N→ℂ)
    (Y₀:Flavors)(ξ η:Fin N→ℂ)(ny:∀a,Y₀ a≠0)(H:L.IsolatedBoundary Y₀ ξ η)
    (HY:Tendsto Y F (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j))):
    Tendsto (fun t=>L.upperC k τ (Y t) (x t) (y t)) F (𝓝 (L.upperC k τ Y₀ ξ η)):=by
  have A:=moving_square_residueA_tendsto Y _ Y₀ _ ny HY ((NZ L.u).div (NX L.x) (H.nx _)) H.otherA
  have C:=moving_square_residueC_tendsto Y _ Y₀ _ ny HY ((NZ L.u).div (NX L.y) (H.nx _)) H.otherC
  have E:Tendsto (fun t=>squareExteriorProduct (fun i=>matter (Y t) (y t L.u/x t i)) L.x L.y) F
      (𝓝 (squareExteriorProduct (fun i=>matter Y₀ (η L.u/ξ i)) L.x L.y)):=
    tendsto_finsetProd _ (fun i h=>moving_square_exterior_matter_tendsto Y _ _ Y₀ _ _ HY (NX i) (NZ L.u)
      (H.nx _) (H.exteriorC i h))
  exact (((tendsto_const_nhds.mul ((NZ L.u).pow k)).mul A).mul C).mul E

theorem upperD_boundary_tendsto(k:ℕ)(τ:ℂ)(Y:ι→Flavors)(x y:ι→Fin N→ℂ)
    (Y₀:Flavors)(ξ η:Fin N→ℂ)(ny:∀a,Y₀ a≠0)(H:L.IsolatedBoundary Y₀ ξ η)
    (HY:Tendsto Y F (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j))):
    Tendsto (fun t=>L.upperD k τ (Y t) (x t) (y t)) F (𝓝 (L.upperD k τ Y₀ ξ η)):=by
  have D:=moving_square_residueD_tendsto Y _ Y₀ _ ny HY ((NZ L.v).div (NX L.x) (H.nx _)) H.otherD
  have B:=moving_square_residueB_tendsto Y _ Y₀ _ ny HY ((NZ L.v).div (NX L.y) (H.nx _)) H.otherB
  have E:Tendsto (fun t=>squareExteriorProduct (fun i=>matter (Y t) (y t L.v/x t i)) L.x L.y) F
      (𝓝 (squareExteriorProduct (fun i=>matter Y₀ (η L.v/ξ i)) L.x L.y)):=
    tendsto_finsetProd _ (fun i h=>moving_square_exterior_matter_tendsto Y _ _ Y₀ _ _ HY (NX i) (NZ L.v)
      (H.nx _) (H.exteriorD i h))
  exact (((tendsto_const_nhds.mul ((NZ L.v).pow k)).mul D).mul B).mul E

#print axioms lowerA_boundary_tendsto
#print axioms upperD_boundary_tendsto
end AlternatingSquareLabels
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
