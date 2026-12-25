import AdS4CFT3.TwistedABJMActualSquareIsolatedChart
import AdS4CFT3.TwistedABJMRankThreeFiveActiveDegeneracy
/-! # Four-active rank-three limits automatically have distinct node roots
A genuine four-flavor square cannot have equal lower or upper
roots internally: that would put a numerator and denominator
divisor on the same edge in the positive principal chamber.
If at most four labels are active, the exterior labels are
inactive and cannot duplicate an active holonomy, because
duplicating a root would also duplicate its singular link.
Thus a rank-three physical four-active boundary itself has
distinct limiting roots, rather than requiring this as an
independent assumption. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

theorem rank_three_four_active_distinct
    {θ:Angles}(P:principalAngles θ){ξ η:Fin 3→ℂ}(nx:∀i,ξ i≠0)
    (Q:ActualFourFlavorSquare (phaseFugacity θ) ξ η)
    (C:(chiralActiveSet (phaseFugacity θ) ξ η).card≤4):
    Function.Injective ξ∧Function.Injective η:=by
  let Y:=phaseFugacity θ
  let L:=Q.L
  obtain ⟨e,E⟩:=rank_three_pair_complement_singleton L.lowerDistinct
  obtain ⟨f,F⟩:=rank_three_pair_complement_singleton L.upperDistinct
  have em:e∈(univ\{L.x,L.y}:Finset (Fin 3)):=by rw [E];simp
  have fm:f∈(univ\{L.u,L.v}:Finset (Fin 3)):=by rw [F];simp
  have rx:ξ L.x≠ξ L.y:=by
    intro H
    exact principal_zero_pole_separation P (nx L.x) ⟨Q.edgeA,H.symm ▸ Q.edgeB⟩
  have ru:η L.u≠η L.v:=by
    intro H
    exact principal_zero_pole_separation P (nx L.x) ⟨Q.edgeA,H.symm ▸ Q.edgeD⟩
  have ex:ξ e≠ξ L.x:=by
    intro H
    have R:=Q.outside_lower_regular C em L.u
    exact R.1 (H.symm ▸ Q.edgeA)
  have ey:ξ e≠ξ L.y:=by
    intro H
    have R:=Q.outside_lower_regular C em L.u
    exact R.2 (H.symm ▸ Q.edgeB)
  have fu:η f≠η L.u:=by
    intro H
    have R:=Q.outside_upper_regular C fm L.x
    exact R.1 (H.symm ▸ Q.edgeA)
  have fv:η f≠η L.v:=by
    intro H
    have R:=Q.outside_upper_regular C fm L.x
    exact R.2 (H.symm ▸ Q.edgeD)
  constructor
  · intro i j H
    rcases rank_three_pair_complement_cases E i with rfl|rfl|rfl <;>
      rcases rank_three_pair_complement_cases E j with rfl|rfl|rfl
    all_goals first | rfl | exact False.elim (rx H) | exact False.elim (rx H.symm) |
      exact False.elim (ex H) | exact False.elim (ex H.symm) |
      exact False.elim (ey H) | exact False.elim (ey H.symm)
  · intro i j H
    rcases rank_three_pair_complement_cases F i with rfl|rfl|rfl <;>
      rcases rank_three_pair_complement_cases F j with rfl|rfl|rfl
    all_goals first | rfl | exact False.elim (ru H) | exact False.elim (ru H.symm) |
      exact False.elim (fu H) | exact False.elim (fu H.symm) |
      exact False.elim (fv H) | exact False.elim (fv H.symm)

#print axioms rank_three_four_active_distinct
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
