import AdS4CFT3.TwistedABJMClosedSquareBoundaryData
import AdS4CFT3.TwistedABJMClosedSquareLoopConstraint
/-! # Necessary finite collision-square constraints for actual moving Bethe vacua
For any finite nonzero limiting spectrum with one isolated
alternating four-flavor chiral square, the genuine moving Bethe
equations imply both the ordinary global balance of the four
regularized row coefficients and the independent first-order
normalized loop constraint. The limits keep every actual
exterior matter factor and need no root separation beyond
the explicit selected-label and regularity hypotheses.
This is a genuine necessary obstruction to an isolated cyclic
finite chiral boundary, not a claim of sufficiency or classification
of overlapping collision cycles. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {N:ℕ}{ι:Type*}{F:Filter ι}[NeBot F]

namespace AlternatingSquareLabels
variable (L:AlternatingSquareLabels N)
theorem actual_isolated_square_limit_constraints(k:ℕ)(τ:ℂ)(Y:ι→Flavors)(x y:ι→Fin N→ℂ)
    (Y₀:Flavors)(ξ η:Fin N→ℂ)(ny:∀a,Y₀ a≠0)(H:L.IsolatedBoundary Y₀ ξ η)
    (HY:Tendsto Y F (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    L.lowerA k Y₀ ξ η*L.lowerB k Y₀ ξ η=L.upperC k τ Y₀ ξ η*L.upperD k τ Y₀ ξ η∧
    L.lowerB k Y₀ ξ η+L.upperC k τ Y₀ ξ η=
      L.lowerB k Y₀ ξ η*(L.upperC k τ Y₀ ξ η+L.lowerA k Y₀ ξ η):=by
  have Z:Tendsto (fun t=>L.a (Y t) (x t) (y t)) F (𝓝 0):=by
    have A:=moving_letter_defect_tendsto Y _ Y₀ _ ny HY ((NZ L.u).div (NX L.x) (H.nx _)) 2
    change Tendsto (fun t=>L.a (Y t) (x t) (y t)) F (𝓝 (L.a Y₀ ξ η)) at A
    rw [H.zeroA] at A
    exact A
  have E:=B.and (R.and S)
  have K:=E.mono (fun t h=>L.actual_closed_square_loop_constraint h.1.2 h.1.1 h.2.1 h.2.2)
  exact finite_closed_square_loop_limit _ _ _ _ _ _ _ _ _ Z
    (L.lowerA_boundary_tendsto k Y x y Y₀ ξ η ny H HY NX NZ)
    (L.lowerB_boundary_tendsto k Y x y Y₀ ξ η ny H HY NX NZ)
    (L.upperC_boundary_tendsto k τ Y x y Y₀ ξ η ny H HY NX NZ)
    (L.upperD_boundary_tendsto k τ Y x y Y₀ ξ η ny H HY NX NZ) K

theorem actual_isolated_square_limit_ratio_proportion(k:ℕ)(τ:ℂ)(Y:ι→Flavors)(x y:ι→Fin N→ℂ)
    (Y₀:Flavors)(ξ η:Fin N→ℂ)(ny:∀a,Y₀ a≠0)(H:L.IsolatedBoundary Y₀ ξ η)
    (HY:Tendsto Y F (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (Ynonzero:∀ᶠt in F,∀a,Y t a≠0)
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    Tendsto (fun t=>L.b (Y t) (x t) (y t)/L.a (Y t) (x t) (y t)) F (𝓝 (L.upperC k τ Y₀ ξ η))∧
    Tendsto (fun t=>L.c (Y t) (x t) (y t)/L.a (Y t) (x t) (y t)) F
      (𝓝 (L.upperC k τ Y₀ ξ η/L.lowerB k Y₀ ξ η))∧
    Tendsto (fun t=>L.d (Y t) (x t) (y t)/L.a (Y t) (x t) (y t)) F (𝓝 (L.lowerA k Y₀ ξ η)):=by
  have A:=L.lowerA_boundary_tendsto k Y x y Y₀ ξ η ny H HY NX NZ
  have B:=L.lowerB_boundary_tendsto k Y x y Y₀ ξ η ny H HY NX NZ
  have C:=L.upperC_boundary_tendsto k τ Y x y Y₀ ξ η ny H HY NX NZ
  have Bn:L.lowerB k Y₀ ξ η≠0:=L.lowerB_boundary_nonzero ny H k
  have E:=Ynonzero.and (R.and S)
  have Fn:∀ᶠt in F,L.lowerB k (Y t) (x t) (y t)≠0:=B.eventually_ne Bn
  refine ⟨C.congr' ?_,(C.div B Bn).congr' ?_,A.congr' ?_⟩
  · filter_upwards [E] with t h
    have W:=L.genuine_upperC_relation h.1 h.2.1 h.2.2
    have nz:L.a (Y t) (x t) (y t)≠0:=
      regular_letter_defect_nonzero _ _ h.1 (h.2.1.2.2 L.x L.u) 2
    exact ((div_eq_iff nz).mpr W).symm
  · filter_upwards [E,Fn] with t h f
    have U:=L.genuine_upperC_relation h.1 h.2.1 h.2.2
    have V:=L.genuine_lowerB_relation h.1 h.2.1 h.2.2
    have nz:L.a (Y t) (x t) (y t)≠0:=
      regular_letter_defect_nonzero _ _ h.1 (h.2.1.2.2 L.x L.u) 2
    apply (div_eq_div_iff f nz).mpr
    exact U.symm.trans (V.trans (mul_comm _ _))
  · filter_upwards [E] with t h
    have W:=L.genuine_lowerA_relation h.1 h.2.1 h.2.2
    have nz:L.a (Y t) (x t) (y t)≠0:=
      regular_letter_defect_nonzero _ _ h.1 (h.2.1.2.2 L.x L.u) 2
    exact ((div_eq_iff nz).mpr W).symm

#print axioms actual_isolated_square_limit_constraints
#print axioms actual_isolated_square_limit_ratio_proportion
end AlternatingSquareLabels
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
