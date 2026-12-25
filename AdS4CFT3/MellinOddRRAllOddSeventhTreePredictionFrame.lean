import AdS4CFT3.MellinOddRRAllOddTreeCut
/-!
# Literal seven-charge physical Einstein-square tree prediction at s19

The original actual seven distinct charges and spinning free
Gram norms enter the finite prediction, independently of any
evaluated descendant-subtracted gain or RR source. Keep this
source-side frame checked without waiting for the two remaining
physical tree coefficient fractions.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhTreeRatio
open Finset
open MellinOddRRAllOddTreeCut (prediction vertex)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSpinningFreeNorm (spin)
noncomputable section
theorem pred6 (l:ℕ):prediction 6 l=
    2*((gravity 0*spectrum 3 6 l)^2/spin 6 0 (2*l)+
      (gravity 1*spectrum 5 5 l)^2/spin 6 1 (2*l)+
      (gravity 2*spectrum 7 4 l)^2/spin 6 2 (2*l)+
      (gravity 3*spectrum 9 3 l)^2/spin 6 3 (2*l)+
      (gravity 4*spectrum 11 2 l)^2/spin 6 4 (2*l)+
      (gravity 5*spectrum 13 1 l)^2/spin 6 5 (2*l)+
      (gravity 6*spectrum 15 0 l)^2/spin 6 6 (2*l)):=by
  unfold prediction vertex
  norm_num only [sum_range_succ,sum_range_zero,zero_add]

#print axioms pred6
end
end AdS4CFT3.MellinOddRRAllOddSeventhTreeRatio
