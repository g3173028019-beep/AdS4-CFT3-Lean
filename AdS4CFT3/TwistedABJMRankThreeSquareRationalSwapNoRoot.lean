import AdS4CFT3.TwistedABJMRankThreeSquareRationalSwapBezout
import AdS4CFT3.TwistedABJMRankThreeSquareReducedRootCovariance
/-! # Independent exchanged denominator orientation as a genuine reduced-root exclusion predicate. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
theorem rational_square_swapped_root_excluded:¬SquareReducedRoot 1 1 rationalSquareSwapY:=by
  rintro ⟨z,r,H,T,P,Q⟩
  exact rational_square_swap_no_physical_reduced_root H T P Q
#print axioms rational_square_swapped_root_excluded
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
