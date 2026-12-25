import AdS4CFT3.TwistedABJMRankThreeSquareSimultaneousSwap
/-! # Existence of a genuine reduced root is covariant under simultaneous doublet exchange. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset
def SquareReducedRoot(k:ℕ)(τ:ℂ)(Y:Flavors):Prop:=
  ∃z r:ℂ,rankThreeAdmissibleRatios Y z r∧
    τ^3*(Y 0*Y 1)^k*r^k=1∧
    rankThreeReducedA Y z*rankThreeReducedB k Y z=
      rankThreeReducedC k τ Y z r*rankThreeReducedD k τ Y z r∧
    rankThreeReducedScale k τ Y z r*(rankThreeReducedC k τ Y z r-rankThreeReducedB k Y z)=
      squareFlavorK Y*rankThreeReducedB k Y z*(rankThreeReducedA Y z-rankThreeReducedC k τ Y z r)

theorem squareReducedRoot_both_swap {k:ℕ}{τ:ℂ}(nt:τ≠0){Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(R:SquareReducedRoot k τ Y):
    SquareReducedRoot k τ (orientDoublets Y true true):=by
  obtain ⟨z,r,H,T,P,Q⟩:=R
  exact ⟨z*Y 0*Y 2,r,both_swap_reduced_constraints k τ nt ny B H T P Q⟩

theorem both_doublet_swap_involutive(Y:Flavors):
    orientDoublets (orientDoublets Y true true) true true=Y:=by
  funext a;fin_cases a <;>rfl

#print axioms squareReducedRoot_both_swap
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
