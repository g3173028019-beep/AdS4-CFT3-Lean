import AdS4CFT3.TwistedABJMRankThreeSquareRationalBezout
import AdS4CFT3.TwistedABJMRankThreeSquareReducedRootCovariance
/-! # Base orientation as a genuine reduced-root exclusion predicate. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
theorem rational_square_base_root_excluded:¬SquareReducedRoot 1 1 rationalSquareY:=by
  rintro ⟨z,r,H,T,P,Q⟩
  exact rational_square_no_common_physical_reduced_root H T P Q
#print axioms rational_square_base_root_excluded
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
