import AdS4CFT3.TwistedABJMRankThreeSquareRatioReduction
import AdS4CFT3.TwistedABJMQuotientRootRealization
/-! # Genuine regularity of all reduced rank-three collision ratios
The exterior ratio reduction has not only two scalar rational
equations but also five explicit matter-regularity conditions:
the relative ratio z, its opposite square partner, both ratios
to the exterior lower root, and the mutual exterior ratio r.
These conditions prevent assigning physical meaning to artificial
common roots introduced by clearing denominators. The scale
factor used in the elimination is likewise nonzero. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset

def rankThreeAdmissibleRatios(Y:Flavors)(z r:ℂ):Prop:=
  z≠0∧r≠0∧regular Y z∧regular Y (z*Y 0*Y 2)∧
    regular Y (r/(z*Y 2))∧regular Y (Y 1*r/z)∧regular Y r

theorem rank_three_exterior_reduced_ratios_regular
    (L:AlternatingSquareLabels 3){Y:Flavors}{ξ η:Fin 3→ℂ}
    (ny:∀a,Y a≠0)(H:L.IsolatedBoundary Y ξ η)
    {e f:Fin 3}(A:∀j,regularEdge Y (ξ e) (η j))(B:∀i,regularEdge Y (ξ i) (η f)):
    rankThreeAdmissibleRatios Y (η f/ξ L.x) (η f/ξ e):=by
  let z:=η f/ξ L.x
  let r:=η f/ξ e
  let x0:=ξ L.x
  have nx:x0≠0:=H.nx _
  have ne:ξ e≠0:=H.nx _
  have nf:η f≠0:=H.ny _
  have nz:z≠0:=div_ne_zero nf nx
  have nr:r≠0:=div_ne_zero nf ne
  obtain ⟨U,_,V,W⟩:=L.isolated_boundary_ratio_values ny H
  have u:η L.u=x0*(Y 2)⁻¹:=by
    have H' := (div_eq_iff nx).mp U
    simpa [mul_comm] using H'
  have v:η L.v=x0*Y 1:=by
    have H':=(div_eq_iff nx).mp W
    simpa [mul_comm] using H'
  have cu:η L.u=Y 0*ξ L.y:=(div_eq_iff (H.nx _)).mp V
  have y0:ξ L.y=x0*((Y 0*Y 2)⁻¹):=by
    apply mul_left_cancel₀ (ny 0)
    rw [←cu,u]
    field_simp [ny 0,ny 2]
  have vf:η f=x0*z:=by unfold z x0;field_simp [H.nx L.x]
  have ve:ξ e=x0*z/r:=by
    apply (eq_div_iff nr).mpr
    rw [←vf]
    unfold r
    field_simp [ne]
  have fB:η f/ξ L.y=z*Y 0*Y 2:=by
    rw [vf,y0]
    field_simp [nx,ny 0,ny 2] <;>ring
  have uE:η L.u/ξ e=r/(z*Y 2):=by
    rw [u,ve]
    field_simp [nx,nz,nr,ny 2] <;>ring
  have vE:η L.v/ξ e=Y 1*r/z:=by
    rw [v,ve]
    field_simp [nx,nz,nr] <;>ring
  have M(i):regular Y (η f/ξ i):=homogeneous_edge_implies_ratio_regular (H.nx i) (B i)
  have N(j):regular Y (η j/ξ e):=homogeneous_edge_implies_ratio_regular ne (A j)
  refine ⟨nz,nr,M L.x,?_,?_,?_,N f⟩
  · rw [←fB];exact M L.y
  · rw [←uE];exact N L.u
  · rw [←vE];exact N L.v

theorem rankThreeAdmissibleScale_nonzero(k:ℕ)(τ:ℂ)(nt:τ≠0){Y:Flavors}
    (ny:∀a,Y a≠0){z r:ℂ}(H:rankThreeAdmissibleRatios Y z r):
    rankThreeReducedScale k τ Y z r≠0:=by
  unfold rankThreeReducedScale
  exact mul_ne_zero (mul_ne_zero nt (pow_ne_zero _ H.1))
    (mul_ne_zero (mul_ne_zero (torus_matter_nz Y _ H.2.2.1 ny)
      (torus_matter_nz Y _ H.2.2.2.1 ny)) (torus_matter_nz Y _ H.2.2.2.2.2.2 ny))

variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem actual_rank_three_regular_ratio_constraints
    (L:AlternatingSquareLabels 3)(k:ℕ)(τ:ℂ)(nt:τ≠0)
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ){θ:Angles}(P:principalAngles θ)
    (ξ η:Fin 3→ℂ)(H:L.IsolatedBoundary (phaseFugacity θ) ξ η)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    let Y₀:=phaseFugacity θ
    ∃z r:ℂ,rankThreeAdmissibleRatios Y₀ z r∧
      τ^3*(Y₀ 0*Y₀ 1)^k*r^k=1∧
      rankThreeReducedA Y₀ z*rankThreeReducedB k Y₀ z=
        rankThreeReducedC k τ Y₀ z r*rankThreeReducedD k τ Y₀ z r∧
      rankThreeReducedScale k τ Y₀ z r*(rankThreeReducedC k τ Y₀ z r-rankThreeReducedB k Y₀ z)=
        squareFlavorK Y₀*rankThreeReducedB k Y₀ z*(rankThreeReducedA Y₀ z-rankThreeReducedC k τ Y₀ z r):=by
  let Y₀:=phaseFugacity θ
  obtain ⟨e,f,E,G,EA,EB,_,U,J,D,C⟩:=actual_rank_three_isolated_square_exterior L k τ nt Y x y P ξ η H HY NX NZ B R S
  let z:=η f/ξ L.x
  let r:=η f/ξ e
  have Ad:=rank_three_exterior_reduced_ratios_regular L (phaseFugacity_nonzero θ) H EA EB
  obtain ⟨A₀,B₀,C₀,D₀,S₀⟩:=rank_three_isolated_exterior_factor_reduction L k τ (phaseFugacity_nonzero θ) H E G U
  rw [A₀,B₀,C₀,D₀] at D
  rw [A₀,B₀,C₀] at C
  have W:=rank_three_scale_elimination (pow_ne_zero k (H.nx L.x)) S₀ D C
  exact ⟨z,r,Ad,J,W⟩

#print axioms actual_rank_three_regular_ratio_constraints
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
