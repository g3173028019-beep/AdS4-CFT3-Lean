import AdS4CFT3.TwistedABJMActualSquareIsolatedChart
import AdS4CFT3.TwistedABJMRankThreeSquareRatioReduction
/-! # Actual generic principal rank-three finite collision dichotomy
Every genuine finite nonzero singular limit at generic principal
angles has a simple four-flavor directed square. Either five or
six gauge-vertex labels are singular-active (the non-isolated
case), or the square accounts for every active label. In the
latter case the true same-doublet chemical permutation aligns
the actual isolated chart, and the complete previously derived
rank-three exterior rational constraints apply. This states the
remaining non-isolated obstruction and the exact isolated scalar
problem separately, rather than making an unsupported
all-rank finite-matter-compactness claim. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset

theorem orientDoublets_continuous(l u:Bool):
    Continuous (fun Y:Flavors=>orientDoublets Y l u):=by
  apply continuous_pi
  intro a
  cases l<;>cases u<;>fin_cases a<;>simp [orientDoublets,continuous_apply]

theorem orientDoublets_nonzero {Y:Flavors}(ny:∀a,Y a≠0)(l u:Bool):
    ∀a,orientDoublets Y l u a≠0:=by
  intro a
  cases l<;>cases u<;>fin_cases a<;>simp [orientDoublets,ny]

variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem generic_principal_rank_three_actual_collision_dichotomy
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    (k:ℕ)(τ:ℂ)(nt:τ≠0)(Y:ι→Flavors)(x y:ι→Fin 3→ℂ)(ξ η:Fin 3→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (singular:∃i j,¬regularEdge (phaseFugacity θ) (ξ i) (η j)):
    5≤(chiralActiveSet (phaseFugacity θ) ξ η).card∨
    ∃l u:Bool,let Y₀:=orientDoublets (phaseFugacity θ) l u
      ∃z r:ℂ,z≠0∧r≠0∧τ^3*(Y₀ 0*Y₀ 1)^k*r^k=1∧
        rankThreeReducedA Y₀ z*rankThreeReducedB k Y₀ z=
          rankThreeReducedC k τ Y₀ z r*rankThreeReducedD k τ Y₀ z r∧
        rankThreeReducedScale k τ Y₀ z r*(rankThreeReducedC k τ Y₀ z r-rankThreeReducedB k Y₀ z)=
          squareFlavorK Y₀*rankThreeReducedB k Y₀ z*(rankThreeReducedA Y₀ z-rankThreeReducedC k τ Y₀ z r):=by
  by_cases H:5≤(chiralActiveSet (phaseFugacity θ) ξ η).card
  · exact Or.inl H
  have C:(chiralActiveSet (phaseFugacity θ) ξ η).card≤4:=by omega
  have Rows:=true_finite_limit_rows k τ Y HY x y ξ η NX NZ S R
  obtain ⟨Q⟩:=generic_rank_three_actual_chiral_square P A nt Rows nx nz singular
  obtain ⟨l,u,H⟩:=Q.principal_square_isolated_after_orientation P A nx nz C
  let Y':ι→Flavors:=fun t=>orientDoublets (Y t) l u
  let θ':Angles:=orientDoublets θ l u
  have HY':Tendsto Y' F (𝓝 (phaseFugacity θ')):=by
    rw [show phaseFugacity θ'=orientDoublets (phaseFugacity θ) l u from orientDoublets_phase θ l u]
    exact (orientDoublets_continuous l u).continuousAt.tendsto.comp HY
  have P':principalAngles θ':=orientDoublets_principal P l u
  have H':Q.L.IsolatedBoundary (phaseFugacity θ') ξ η:=by
    rw [show phaseFugacity θ'=orientDoublets (phaseFugacity θ) l u from orientDoublets_phase θ l u]
    exact H
  have B':∀ᶠt in F,balanced (Y' t)∧∀a,Y' t a≠0:=B.mono
    (fun t h=>⟨orientDoublets_balanced h.1 l u,orientDoublets_nonzero h.2 l u⟩)
  have R':∀ᶠt in F,configurationRegular (Y' t) (x t) (y t):=R.mono
    (fun t h=>(orientDoublets_original_regular (Y t) l u (x t) (y t)).mpr h)
  have S':∀ᶠt in F,solutions k τ (Y' t) (x t) (y t):=S.mono
    (fun t h=>(orientDoublets_original_solutions k τ (Y t) l u (x t) (y t)).mpr h)
  have K:=actual_rank_three_isolated_square_two_rational_equations Q.L k τ nt Y' x y P' ξ η H' HY' NX NZ B' R' S'
  rw [show phaseFugacity θ'=orientDoublets (phaseFugacity θ) l u from orientDoublets_phase θ l u] at K
  exact Or.inr ⟨l,u,K⟩

#print axioms generic_principal_rank_three_actual_collision_dichotomy
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
