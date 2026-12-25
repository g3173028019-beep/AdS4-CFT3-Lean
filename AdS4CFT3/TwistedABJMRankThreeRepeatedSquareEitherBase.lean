import AdS4CFT3.TwistedABJMRankThreeRepeatedLowerExclusion
import AdS4CFT3.TwistedABJMRankThreeRepeatedUpperExclusion
import AdS4CFT3.TwistedABJMGenericPrincipalMonomialRigidity
import AdS4CFT3.TwistedABJMPhysicalDoubletOrientation
/-! # Opposite numerator base for either repeated gauge node
If the extra lower or upper label duplicates the second square
root, choose the opposite zero edge as base. Swap both within-
chirality flavor doublets and both pairs of the square labels.
This preserves the actual original moving Bethe equations,
matter regularity, unit/balanced chemical data, generic monomial
rigidity, and the regular exterior row. The verified duplicate
first-root exclusion then applies to the second root, without
assuming any unproved symmetry of the singular collision rate. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset

def AlternatingSquareLabels.opposite {N:ℕ}(L:AlternatingSquareLabels N):AlternatingSquareLabels N where
  x:=L.y
  y:=L.x
  u:=L.v
  v:=L.u
  lowerDistinct:=L.lowerDistinct.symm
  upperDistinct:=L.upperDistinct.symm

theorem square_pattern_opposite {Y:Flavors}{x y u v:ℂ}
    (P:SquareValuePattern Y x y u v):
    SquareValuePattern (orientDoublets Y true true) y x v u:=
  ⟨P.zeroB,P.zeroA,P.poleD,P.poleC⟩

theorem squareFlavorRegular_both_swap {Y:Flavors}(R:SquareFlavorRegular Y):
    SquareFlavorRegular (orientDoublets Y true true):=
  ⟨orientDoublets_nonzero R.ny true true,R.lowerPair.symm,R.upperPair.symm,
    R.cross13,R.cross12,R.cross03,R.cross02,orientDoublets_balanced R.balanced true true⟩
theorem chemical_unit_orient {Y:Flavors}(U:∀a,‖Y a‖=1)(l u:Bool):
    ∀a,‖orientDoublets Y l u a‖=1:=by
  cases l <;>cases u <;>intro a <;>fin_cases a <;>simp [orientDoublets,U]

variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem rank_three_repeated_either_base_impossible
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
    (D:((ξ e=ξ L.x∨ξ e=ξ L.y)∧∀i,regularEdge Y₀ (ξ i) (η f))∨
      ((η f=η L.u∨η f=η L.v)∧∀j,regularEdge Y₀ (ξ e) (η j))):False:=by
  let V₀:=orientDoublets Y₀ true true
  let V:ι→Flavors:=fun t=>orientDoublets (Y t) true true
  have RV:SquareFlavorRegular V₀:=squareFlavorRegular_both_swap R₀
  have UV:∀a,‖V₀ a‖=1:=chemical_unit_orient U true true
  have MV:BalancedMonomialOnly V₀:=orientDoublets_balanced_monomial_only M true true
  have HV:Tendsto V F (𝓝 V₀):=(orientDoublets_continuous true true).continuousAt.tendsto.comp HY
  have BV:∀ᶠt in F,balanced (V t)∧∀a,V t a≠0:=B.mono (fun t H=>
    ⟨orientDoublets_balanced H.1 true true,orientDoublets_nonzero H.2 true true⟩)
  have RV':∀ᶠt in F,configurationRegular (V t) (x t) (y t):=
    R.mono (fun t H=>(orientDoublets_original_regular (Y t) true true (x t) (y t)).mpr H)
  have SV:∀ᶠt in F,solutions k τ (V t) (x t) (y t):=
    S.mono (fun t H=>(orientDoublets_original_solutions k τ (Y t) true true (x t) (y t)).mpr H)
  let K:=L.opposite
  have EV:(univ\{K.x,K.y}:Finset (Fin 3))={e}:=by change (univ\{L.y,L.x}:Finset (Fin 3))={e};rw [pair_comm];exact E
  have GV:(univ\{K.u,K.v}:Finset (Fin 3))={f}:=by change (univ\{L.v,L.u}:Finset (Fin 3))={f};rw [pair_comm];exact G
  have PV:SquareValuePattern V₀ (ξ K.x) (ξ K.y) (η K.u) (η K.v):=square_pattern_opposite P
  rcases D with ⟨dup|dup,ext⟩|⟨dup|dup,ext⟩
  · exact rank_three_actual_repeated_lower_generic_impossible R₀ U M Y x y ξ η nx nz HY NX NZ B W R hk hr T S L P E G dup ext
  · have ext':∀i,regularEdge V₀ (ξ i) (η f):=fun i=>(orientDoublets_edge_regular Y₀ true true _ _).mpr (ext i)
    exact rank_three_actual_repeated_lower_generic_impossible RV UV MV V x y ξ η nx nz HV NX NZ BV W RV' hk hr T SV K PV EV GV dup ext'
  · exact rank_three_actual_repeated_upper_generic_impossible R₀ U M Y x y ξ η nx nz HY NX NZ B W R hk hr T S L P E G dup ext
  · have ext':∀j,regularEdge V₀ (ξ e) (η j):=fun j=>(orientDoublets_edge_regular Y₀ true true _ _).mpr (ext j)
    exact rank_three_actual_repeated_upper_generic_impossible RV UV MV V x y ξ η nx nz HV NX NZ BV W RV' hk hr T SV K PV EV GV dup ext'

#print axioms rank_three_repeated_either_base_impossible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
