import AdS4CFT3.TwistedABJMRankThreeSquareRationalAllOrientations
import AdS4CFT3.TwistedABJMRankThreeSquareRationalPrincipalAngles
/-! # Transfer all four exact reduced exclusion certificates to true finite Bethe limits. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset
variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem rational_principal_point_no_actual_isolated_square
    (L:AlternatingSquareLabels 3)(l u:Bool)
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ)(ξ η:Fin 3→ℂ)
    (H:L.IsolatedBoundary (orientDoublets rationalSquareY l u) ξ η)
    (HY:Tendsto Y F (𝓝 (orientDoublets rationalSquareY l u)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions 1 1 (Y t) (x t) (y t)):False:=by
  let θ:=orientDoublets rationalSquareAngles l u
  have P:principalAngles θ:=orientDoublets_principal rational_square_angles_principal l u
  have E:phaseFugacity θ=orientDoublets rationalSquareY l u:=by
    unfold θ;rw [orientDoublets_phase,rational_square_phase_realization]
  rw [←E] at H HY
  have K:=actual_rank_three_regular_ratio_constraints L 1 1 one_ne_zero Y x y P ξ η H HY NX NZ B R S
  change SquareReducedRoot 1 1 (phaseFugacity θ) at K
  rw [E] at K
  exact rational_square_all_orientations_no_reduced_root l u K

#print axioms rational_principal_point_no_actual_isolated_square
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
