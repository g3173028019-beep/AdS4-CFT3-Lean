import AdS4CFT3.TwistedABJMClosedSquareExteriorConstraints
import AdS4CFT3.TwistedABJMPrincipalDivisorSeparation
/-! # No extra flavor assumption at an isolated principal square
On the standard positive principal chamber, every distinct
chemical pair has product different from one. The remaining
within-doublet distinction needed for the common square residue
follows from isolated-square regularity itself: a second same
orientation defect at the same internal edge would violate the
three-letter residue hypothesis. Hence the exterior-only loop
constraints apply to every isolated principal square, with no
separate chemical irrationality assumption. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter
variable {N:ℕ}
namespace AlternatingSquareLabels
variable (L:AlternatingSquareLabels N)

theorem principal_isolated_square_flavor_regular {θ:Angles}(P:principalAngles θ)
    {ξ η:Fin N→ℂ}(H:L.IsolatedBoundary (phaseFugacity θ) ξ η):
    SquareFlavorRegular (phaseFugacity θ):=by
  let Y:=phaseFugacity θ
  have ny:∀a,Y a≠0:=phaseFugacity_nonzero θ
  obtain ⟨A,B,C,D⟩:=L.isolated_boundary_ratio_values ny H
  refine ⟨ny,?_,?_,phase_pair_not_inverse P (by decide),phase_pair_not_inverse P (by decide),
    phase_pair_not_inverse P (by decide),phase_pair_not_inverse P (by decide),phaseFugacity_balanced P⟩
  · intro E
    change Y 0=Y 1 at E
    have F:=H.otherC 1 (by decide)
    change 1-(η L.u/ξ L.y)/Y 1≠0 at F
    rw [C,E,div_self (ny 1),sub_self] at F
    exact F rfl
  · intro E
    change Y 2=Y 3 at E
    have F:=H.otherA 3 (by decide)
    change 1-Y 3*(η L.u/ξ L.x)≠0 at F
    rw [A,←E,mul_inv_cancel₀ (ny 2),sub_self] at F
    exact F rfl

variable {ι:Type*}{l:Filter ι}[NeBot l]
theorem actual_principal_isolated_square_exterior_limit(k:ℕ)(τ:ℂ)(Y:ι→Flavors)(x y:ι→Fin N→ℂ)
    {θ:Angles}(P:principalAngles θ)(ξ η:Fin N→ℂ)
    (H:L.IsolatedBoundary (phaseFugacity θ) ξ η)
    (HY:Tendsto Y l (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) l (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) l (𝓝 (η j)))
    (B:∀ᶠt in l,balanced (Y t)∧∀a,Y t a≠0)
    (R:∀ᶠt in l,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in l,solutions k τ (Y t) (x t) (y t)):
    L.exteriorA k (phaseFugacity θ) ξ η*L.exteriorB k (phaseFugacity θ) ξ η=
      L.exteriorC k τ (phaseFugacity θ) ξ η*L.exteriorD k τ (phaseFugacity θ) ξ η∧
    L.exteriorC k τ (phaseFugacity θ) ξ η-L.exteriorB k (phaseFugacity θ) ξ η=
      squareFlavorK (phaseFugacity θ)*L.exteriorB k (phaseFugacity θ) ξ η*
        (L.exteriorA k (phaseFugacity θ) ξ η-L.exteriorC k τ (phaseFugacity θ) ξ η):=
  L.actual_isolated_square_exterior_limit k τ Y x y (phaseFugacity θ) ξ η
    (L.principal_isolated_square_flavor_regular P H) H HY NX NZ B R S

#print axioms actual_principal_isolated_square_exterior_limit
end AlternatingSquareLabels
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
