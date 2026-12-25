import AdS4CFT3.TwistedABJMRankThreeSquareRationalBaseNoRoot
import AdS4CFT3.TwistedABJMRankThreeSquareRationalSwapNoRoot
import AdS4CFT3.TwistedABJMRankThreeSquareTwoOrientationCertificate
/-! # All four physical isolated-square orientations excluded at one actual point
Both inequivalent denominator-label orientations of the exact
rational principal point have independently checked Bezout
certificates. Picking the opposite numerator edge as base
exchanges both doublets and transforms z by Y₀Y₂, preserving
the actual reduced equations and their physical admissibility.
These identities cover the other two orientations exactly.
The resulting finite-rank statement excludes every actual
isolated square chart at k=1,τ=1 at this point, but does not
exclude simultaneous Weyl/matter collisions or the other
resonant sectors (the sample itself has extra phase relations). -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset

theorem rational_square_all_orientations_no_reduced_root(l u:Bool):
    ¬SquareReducedRoot 1 1 (orientDoublets rationalSquareY l u):=
  square_no_root_all_orientations one_ne_zero rational_square_nonzero rational_square_balanced
    rational_square_base_root_excluded rational_square_swapped_root_excluded l u

#print axioms rational_square_all_orientations_no_reduced_root
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
