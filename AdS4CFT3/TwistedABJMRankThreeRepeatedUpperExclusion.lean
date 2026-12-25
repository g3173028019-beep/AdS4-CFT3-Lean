import AdS4CFT3.TwistedABJMRankThreeRepeatedUpperTrueRows
import AdS4CFT3.TwistedABJMRepeatedSquareUpperPhaseObstruction
import AdS4CFT3.TwistedABJMFiniteRegularRowLimit
/-! # Actual phase obstruction for a repeated-upper rank-three boundary
The remaining upper label duplicates the first upper square
root and the exterior lower row is fully matter-regular.
As for the repeated lower case, the finite characteristic
multiplicity is inherited from genuine distinct regular
solutions, not postulated for a singular Bethe branch.
The genuine upper derivative, regular lower row and determinant
conservation together exclude this boundary at generic physical
unit chemical phases and finite-order topological fugacity. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset Polynomial
variable {ι:Type*}{F:Filter ι}[NeBot F]

theorem rank_three_repeated_upper_actual_constraints
    {Y₀:Flavors}(R₀:SquareFlavorRegular Y₀)
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ)(ξ η:Fin 3→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (HY:Tendsto Y F (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    {k:ℕ}{τ:ℂ}(S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (L:AlternatingSquareLabels 3)(P:SquareValuePattern Y₀ (ξ L.x) (ξ L.y) (η L.u) (η L.v))
    {e f:Fin 3}(E:(univ\{L.x,L.y}:Finset (Fin 3))={e})
    (G:(univ\{L.u,L.v}:Finset (Fin 3))={f})
    (dup:η f=η L.u)(ext:∀j,regularEdge Y₀ (ξ e) (η j)):
    let z:=η L.u
    let t:=z/ξ e
    regular Y₀ t∧regular Y₀ (t*Y₀ 1*Y₀ 2)∧τ^3*(Y₀ 0*Y₀ 1)^k*t^k=1∧
      τ*z^k*squareFlavorK Y₀*matter Y₀ t=1∧
      (z/t)^k*((matter Y₀ t)^2*matter Y₀ (t*Y₀ 1*Y₀ 2))=1:=by
  have A:f∉({L.u,L.v}:Finset (Fin 3)):=by
    have Q:f∈(univ\{L.u,L.v}:Finset (Fin 3)):=by rw [G];simp
    exact (mem_sdiff.mp Q).2
  have fu:f≠L.u:=fun H=>A (by simp [H])
  have D:=(actual_finite_limit_repeated_derivative_zero k τ Y x y Y₀ ξ η R₀.ny R₀.balanced
    HY NX NZ B W R S).2 f L.u fu dup
  rw [dup] at D
  have B1:regular Y₀ (η L.u/ξ e):=homogeneous_edge_implies_ratio_regular (nx e) (ext _)
  have J:η L.v/ξ e=(η L.u/ξ e)*Y₀ 1*Y₀ 2:=by rw [P.poleD,P.zeroA];ring
  have B2:regular Y₀ ((η L.u/ξ e)*Y₀ 1*Y₀ 2):=by
    rw [←J];exact homogeneous_edge_implies_ratio_regular (nx e) (ext _)
  have det:(∏i:Fin 3,ξ i)^k=τ^3*(∏j:Fin 3,η j)^k:=by
    simpa using true_finite_limit_cartan_det k τ Y x y ξ η NX NZ S
  have S':lowRow k Y₀ ξ η e=1:=
    true_finite_regular_lower_row_limit k τ Y x y Y₀ ξ η e HY (NX e) NZ (nx e) ext S
  exact ⟨B1,B2,rank_three_repeated_upper_cartan_ratio nx L P E G dup det,
    rank_three_repeated_upper_true_K R₀ (nz L.u) L.lowerDistinct E (nx e) P.zeroA P.poleC.symm B1 D,
    rank_three_repeated_upper_exterior_row nx L (nz L.u) P G dup S'⟩

theorem rank_three_actual_repeated_upper_generic_impossible
    {Y₀:Flavors}(R₀:SquareFlavorRegular Y₀)(U:∀a,‖Y₀ a‖=1)(M:BalancedMonomialOnly Y₀)
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ)(ξ η:Fin 3→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (HY:Tendsto Y F (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)(S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (L:AlternatingSquareLabels 3)(P:SquareValuePattern Y₀ (ξ L.x) (ξ L.y) (η L.u) (η L.v))
    {e f:Fin 3}(E:(univ\{L.x,L.y}:Finset (Fin 3))={e})
    (G:(univ\{L.u,L.v}:Finset (Fin 3))={f})
    (dup:η f=η L.u)(ext:∀j,regularEdge Y₀ (ξ e) (η j)):False:=by
  obtain ⟨A,J,D,C,F⟩:=rank_three_repeated_upper_actual_constraints R₀ Y x y ξ η nx nz HY NX NZ B W R S L P E G dup ext
  exact repeated_upper_generic_phase_impossible U R₀ M hk hr T A J D C F

#print axioms rank_three_repeated_upper_actual_constraints
#print axioms rank_three_actual_repeated_upper_generic_impossible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
