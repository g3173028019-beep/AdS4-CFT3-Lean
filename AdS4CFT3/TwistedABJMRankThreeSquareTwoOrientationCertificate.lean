import AdS4CFT3.TwistedABJMRankThreeSquareReducedRootCovariance
import AdS4CFT3.TwistedABJMRankThreeGenericFiniteBoundaryDichotomy
/-! # Two reduced-root exclusions suffice for all four orientations
The opposite-base covariance is involutive. Hence a no-root
certificate for each of the two inequivalent denominator
orientations yields all four no-root certificates, at arbitrary
positive rank-three level and topological parameter. The
statement is independent of any specific rational fixture. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape

theorem square_no_root_all_orientations {k:ℕ}{τ:ℂ}(nt:τ≠0)
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (H₀:¬SquareReducedRoot k τ Y)
    (H₁:¬SquareReducedRoot k τ (orientDoublets Y true false)):
    ∀l u:Bool,¬SquareReducedRoot k τ (orientDoublets Y l u):=by
  intro l u
  cases l <;>cases u
  · have E:orientDoublets Y false false=Y:=by funext a;fin_cases a <;>rfl
    rw [E];exact H₀
  · intro H
    have X:=squareReducedRoot_both_swap nt
      (orientDoublets_nonzero ny false true) (orientDoublets_balanced B false true) H
    have E:orientDoublets (orientDoublets Y false true) true true=orientDoublets Y true false:=by
      funext a;fin_cases a <;>rfl
    rw [E] at X
    exact H₁ X
  · exact H₁
  · intro H
    have X:=squareReducedRoot_both_swap nt
      (orientDoublets_nonzero ny true true) (orientDoublets_balanced B true true) H
    rw [both_doublet_swap_involutive] at X
    exact H₀ X

#print axioms square_no_root_all_orientations
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
