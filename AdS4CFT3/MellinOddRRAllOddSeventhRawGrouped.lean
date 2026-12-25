import AdS4CFT3.MellinOddRRAllOddUniversalRawNormalization
/-!
# True new s19/physical τ15 RR outer modes, grouped by displacement

Use the actual universal short projector at u=4, where the
twenty original Barnes modes have eight coincident reciprocal
labels. Their coefficients are exact finite combinations of C
and T, with no new CFT tree quantities as inputs.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhRawGrouped
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddHigherRawSpin (mix)
open MellinOddRRAllOddUniversalShortRawProjector (shortSum reciprocal)
noncomputable section
attribute [local irreducible] reciprocal

theorem grouped (J:ℕ):shortSum 4 J=
    (38097934875/16:ℚ)*reciprocal 4 0 J+
    (3642563925/2:ℚ)*reciprocal 4 1 J+
    (2631442275/2:ℚ)*reciprocal 4 2 J+
    (880919550:ℚ)*reciprocal 4 3 J+
    (529313400:ℚ)*reciprocal 4 4 J+
    (268560000:ℚ)*reciprocal 4 5 J+
    (100353600:ℚ)*reciprocal 4 6 J+
    (18144000:ℚ)*reciprocal 4 7 J :=by
  unfold shortSum mix
  norm_num [sum_range_succ,sum_range_zero,MellinOddRRAllOddBarnesModePolynomial.C,
    MellinOddRRAllOddBarnesOuterHigher.T,poch,Nat.factorial,Nat.choose] <;> ring

#print axioms grouped
end
end AdS4CFT3.MellinOddRRAllOddSeventhRawGrouped
