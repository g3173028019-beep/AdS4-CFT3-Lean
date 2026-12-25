import AdS4CFT3.TwistedABJMRankThreeRepeatedLowerTrueRows
import AdS4CFT3.TwistedABJMRepeatedSquareLowerPhaseObstruction
import AdS4CFT3.TwistedABJMFiniteRegularRowLimit
/-! # Actual phase obstruction for a repeated-lower rank-three boundary
For a genuine moving Weyl-distinct original solution family,
suppose the finite nonzero limit contains an oriented chiral
square, the remaining lower label duplicates the first square
lower root, and the remaining upper row is entirely regular.
The actual characteristic multiplicity, regular exterior row
continuity, and exact Cartan determinant conservation imply
the phase obstruction τ⁴(Y₀Y₁)^(2k)=1. At generic chemical
parameters and a finite-order topological phase such a limit
cannot arise. The dual repeated-upper and orientation coverage
are separate steps, not inferred from this theorem alone. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset Polynomial
variable {ι:Type*}{F:Filter ι}[NeBot F]

theorem rank_three_repeated_lower_actual_constraints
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
    (dup:ξ e=ξ L.x)(ext:∀i,regularEdge Y₀ (ξ i) (η f)):
    let z:=ξ L.x
    let t:=η f/z
    regular Y₀ t∧regular Y₀ (t*Y₀ 0*Y₀ 2)∧τ^3*(Y₀ 0*Y₀ 1)^k*t^k=1∧
      z^k*(-squareFlavorK Y₀)*matter Y₀ t=1∧
      τ*(z*t)^k*((matter Y₀ t)^2*matter Y₀ (t*Y₀ 0*Y₀ 2))=1:=by
  have F:e∉({L.x,L.y}:Finset (Fin 3)):=by
    have Q:e∈(univ\{L.x,L.y}:Finset (Fin 3)):=by rw [E];simp
    exact (mem_sdiff.mp Q).2
  have ex:e≠L.x:=fun H=>F (by simp [H])
  have D:=(actual_finite_limit_repeated_derivative_zero k τ Y x y Y₀ ξ η R₀.ny R₀.balanced
    HY NX NZ B W R S).1 e L.x ex dup
  rw [dup] at D
  have A:regular Y₀ (η f/ξ L.x):=homogeneous_edge_implies_ratio_regular (nx _) (ext _)
  have J:η f/ξ L.y=(η f/ξ L.x)*Y₀ 0*Y₀ 2:=by
    field_simp [nx L.x,nx L.y]
    rw [P.zeroA,P.poleC]
    ring
  have A':regular Y₀ ((η f/ξ L.x)*Y₀ 0*Y₀ 2):=by
    rw [←J];exact homogeneous_edge_implies_ratio_regular (nx _) (ext _)
  have det:(∏i:Fin 3,ξ i)^k=τ^3*(∏j:Fin 3,η j)^k:=by
    simpa using true_finite_limit_cartan_det k τ Y x y ξ η NX NZ S
  have S':highRow k τ Y₀ ξ η f=1:=
    true_finite_regular_upper_row_limit k τ Y x y Y₀ ξ η f HY NX (NZ f) nx ext S
  exact ⟨A,A',rank_three_repeated_lower_cartan_ratio R₀.ny nx L P E G dup det,
    rank_three_repeated_lower_true_K R₀ (nx L.x) L.upperDistinct G P.zeroA P.poleD.symm A D,
    rank_three_repeated_lower_exterior_row R₀.ny nx L P E dup S'⟩

theorem rank_three_actual_repeated_lower_generic_impossible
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
    (dup:ξ e=ξ L.x)(ext:∀i,regularEdge Y₀ (ξ i) (η f)):False:=by
  obtain ⟨A,J,D,C,F⟩:=rank_three_repeated_lower_actual_constraints R₀ Y x y ξ η nx nz HY NX NZ B W R S L P E G dup ext
  exact repeated_lower_generic_phase_impossible U R₀ M hk hr T A J D C F

#print axioms rank_three_repeated_lower_actual_constraints
#print axioms rank_three_actual_repeated_lower_generic_impossible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
