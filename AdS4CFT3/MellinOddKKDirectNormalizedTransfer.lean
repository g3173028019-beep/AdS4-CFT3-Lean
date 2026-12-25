import AdS4CFT3.MellinOddKKDisplacementNormalizedPivot
import AdS4CFT3.MellinOddKKScalarTopRoot
/-!
# Hybrid exact readout of the original full even descendant

Use the exact isolated-root formula for the highest wave at
every depth, and the displacement-pruned normalized pivot for
the other waves. Both were separately proved equal to the same
original projected Ward integral. This is an algorithmic
selection between exact identities, not a spectrum assumption.
-/
namespace AdS4CFT3.MellinOddKKDirectNormalizedTransfer
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def computed (p i j d l:ℕ):ℚ:=
  if j=l then MellinOddKKScalarTopRoot.computed p i j d
  else MellinOddKKDisplacementNormalizedPivot.computed p i j d l

theorem exact (p i j d l:ℕ) (hp:1<(p:ℚ)):
    computed p i j d l=transfer p i (2*j) d (2*l):=by
  unfold computed
  split_ifs with H
  · subst l
    exact MellinOddKKScalarTopRoot.exact p i j d hp
  · exact MellinOddKKDisplacementNormalizedPivot.exact p i j d l hp

#print axioms exact
end
end AdS4CFT3.MellinOddKKDirectNormalizedTransfer
