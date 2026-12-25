import AdS4CFT3.TwistedABJMRankThreeIsolatedSquareLimit
/-! # Rank-three isolated square reduced to two true rational equations
Let z be the exterior upper holonomy divided by the first
square lower root, and r the exterior mutual ratio. The
global determinant fixes τ³(Y₀Y₁)^k r^k=1. The four exterior
row factors share the same nonzero scale σ=x₀^k; the remaining
four expressions depend only on z,r and the actual four-flavor
matter ratio. The regular exterior upper row gives σ S=1.
Eliminating σ from the true cyclic constraints yields exactly
ab=cd and S(c−b)=K b(a−c). Thus there are two rational equations
of a single nonzero ratio z on each of finitely many possible r
branches. No unproved sufficiency or branch absence is claimed. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset

def rankThreeReducedA(Y:Flavors)(z:ℂ):ℂ:=matter Y z
def rankThreeReducedB(k:ℕ)(Y:Flavors)(z:ℂ):ℂ:=
  ((Y 0*Y 2)⁻¹)^k*matter Y (z*Y 0*Y 2)
def rankThreeReducedC(k:ℕ)(τ:ℂ)(Y:Flavors)(z r:ℂ):ℂ:=
  τ*((Y 2)⁻¹)^k*matter Y (r/(z*Y 2))
def rankThreeReducedD(k:ℕ)(τ:ℂ)(Y:Flavors)(z r:ℂ):ℂ:=
  τ*(Y 1)^k*matter Y (Y 1*r/z)
def rankThreeReducedScale(k:ℕ)(τ:ℂ)(Y:Flavors)(z r:ℂ):ℂ:=
  τ*z^k*(matter Y z*matter Y (z*Y 0*Y 2)*matter Y r)

theorem rank_three_scale_elimination {σ S K a b c d:ℂ}(ns:σ≠0)(E:σ*S=1)
    (P:(σ*a)*(σ*b)=(σ*c)*(σ*d))
    (Q:σ*c-σ*b=K*(σ*b)*(σ*a-σ*c)):
    a*b=c*d∧S*(c-b)=K*b*(a-c):=by
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 ns)
    linear_combination P
  · apply mul_left_cancel₀ ns
    linear_combination S*Q+σ*K*b*(a-c)*E

set_option maxHeartbeats 400000 in
theorem rank_three_isolated_exterior_factor_reduction
    (L:AlternatingSquareLabels 3)(k:ℕ)(τ:ℂ){Y:Flavors}{ξ η:Fin 3→ℂ}
    (ny:∀a,Y a≠0)(H:L.IsolatedBoundary Y ξ η)
    {e f:Fin 3}(E:(univ\{L.x,L.y}:Finset (Fin 3))={e})
    (F:(univ\{L.u,L.v}:Finset (Fin 3))={f})
    (S:highRow k τ Y ξ η f=1):
    let z:=η f/ξ L.x
    let r:=η f/ξ e
    let σ:=(ξ L.x)^k
    L.exteriorA k Y ξ η=σ*rankThreeReducedA Y z∧
    L.exteriorB k Y ξ η=σ*rankThreeReducedB k Y z∧
    L.exteriorC k τ Y ξ η=σ*rankThreeReducedC k τ Y z r∧
    L.exteriorD k τ Y ξ η=σ*rankThreeReducedD k τ Y z r∧
    σ*rankThreeReducedScale k τ Y z r=1:=by
  let z:=η f/ξ L.x
  let r:=η f/ξ e
  let x0:=ξ L.x
  let σ:=x0^k
  have nx:x0≠0:=H.nx _
  have ne:ξ e≠0:=H.nx _
  have nf:η f≠0:=H.ny _
  have nz:z≠0:=div_ne_zero nf nx
  have nr:r≠0:=div_ne_zero nf ne
  obtain ⟨A,B,C,D⟩:=L.isolated_boundary_ratio_values ny H
  have u:η L.u=x0*(Y 2)⁻¹:=by
    have H' := (div_eq_iff nx).mp A
    simpa [mul_comm] using H'
  have v:η L.v=x0*Y 1:=by
    have H':=(div_eq_iff nx).mp D
    simpa [mul_comm] using H'
  have cu:η L.u=Y 0*ξ L.y:=(div_eq_iff (H.nx _)).mp C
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
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold AlternatingSquareLabels.exteriorA squareExteriorProduct rankThreeReducedA
    rw [F,prod_singleton]
  · unfold AlternatingSquareLabels.exteriorB squareExteriorProduct rankThreeReducedB
    rw [F,prod_singleton]
    change (ξ L.y)^k*matter Y (η f/ξ L.y)=σ*(((Y 0*Y 2)⁻¹)^k*matter Y (z*Y 0*Y 2))
    rw [fB,y0,mul_pow]
    unfold σ
    ring
  · unfold AlternatingSquareLabels.exteriorC squareExteriorProduct rankThreeReducedC
    rw [E,prod_singleton,uE,u,mul_pow]
    change τ*(x0^k*((Y 2)⁻¹)^k)*matter Y (r/(z*Y 2))=x0^k*(τ*((Y 2)⁻¹)^k*matter Y (r/(z*Y 2)))
    ring
  · unfold AlternatingSquareLabels.exteriorD squareExteriorProduct rankThreeReducedD
    rw [E,prod_singleton,vE,v,mul_pow]
    change τ*(x0^k*(Y 1)^k)*matter Y (Y 1*r/z)=x0^k*(τ*(Y 1)^k*matter Y (Y 1*r/z))
    ring
  · unfold highRow at S
    rw [rank_three_product_split _ L.lowerDistinct E,fB] at S
    change τ*((η f)^k*(matter Y z*matter Y (z*Y 0*Y 2)*matter Y r))=1 at S
    rw [vf,mul_pow] at S
    change x0^k*(τ*z^k*(matter Y z*matter Y (z*Y 0*Y 2)*matter Y r))=1
    linear_combination S

variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem actual_rank_three_isolated_square_two_rational_equations
    (L:AlternatingSquareLabels 3)(k:ℕ)(τ:ℂ)(nt:τ≠0)
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ){θ:Angles}(P:principalAngles θ)
    (ξ η:Fin 3→ℂ)(H:L.IsolatedBoundary (phaseFugacity θ) ξ η)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    let Y₀:=phaseFugacity θ
    ∃z r:ℂ,z≠0∧r≠0∧τ^3*(Y₀ 0*Y₀ 1)^k*r^k=1∧
      rankThreeReducedA Y₀ z*rankThreeReducedB k Y₀ z=
        rankThreeReducedC k τ Y₀ z r*rankThreeReducedD k τ Y₀ z r∧
      rankThreeReducedScale k τ Y₀ z r*(rankThreeReducedC k τ Y₀ z r-rankThreeReducedB k Y₀ z)=
        squareFlavorK Y₀*rankThreeReducedB k Y₀ z*(rankThreeReducedA Y₀ z-rankThreeReducedC k τ Y₀ z r):=by
  let Y₀:=phaseFugacity θ
  obtain ⟨e,f,E,G,_,_,_,U,J,D,C⟩:=actual_rank_three_isolated_square_exterior L k τ nt Y x y P ξ η H HY NX NZ B R S
  let z:=η f/ξ L.x
  let r:=η f/ξ e
  let σ:=(ξ L.x)^k
  have V:=rank_three_isolated_exterior_factor_reduction L k τ (phaseFugacity_nonzero θ) H E G U
  obtain ⟨A₀,B₀,C₀,D₀,S₀⟩:=V
  rw [A₀,B₀,C₀,D₀] at D
  rw [A₀,B₀,C₀] at C
  have W:=rank_three_scale_elimination (pow_ne_zero k (H.nx L.x)) S₀ D C
  exact ⟨z,r,div_ne_zero (H.ny f) (H.nx L.x),div_ne_zero (H.ny f) (H.nx e),J,W⟩

#print axioms actual_rank_three_isolated_square_two_rational_equations
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
