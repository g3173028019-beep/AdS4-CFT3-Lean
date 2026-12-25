import AdS4CFT3.MellinOddKKTriangularReplay
import AdS4CFT3.MellinOddKKThirdFingerprintContract
/-!
# Unconditional third radial primaries at the first physical odd charges

The indeterminate-charge third-row fingerprint is a separate open
verification. At p=3 and p=5 the local replay is small enough to check the
whole ten-cell triangle directly in the Lean kernel, starting from the
Barnes source and the actual Mack projections (rather than the proposed
third-row rational fingerprint). This yields exact finite-charge primaries
and exact measured cubic shell differences with no continuum premise.
Two physical samples are not asserted to determine a rational function.
-/
namespace AdS4CFT3.MellinOddKKThirdPhysicalSlices
open MellinOddKKTriangularReplay (consistentCell proposed finite_three)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKThirdFingerprintContract (finiteCFT converted)
open MellinOddKKThirdEdgeShape (thirdPrimary thresholdStep contactStep H1 H2)
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000

theorem pThree_certificate :
    ∀q l:Fin 4,q.val+l.val≤3→consistentCell 3 q l := by decide +kernel

theorem pFive_certificate :
    ∀q l:Fin 4,q.val+l.val≤3→consistentCell 5 q l := by decide +kernel

theorem pThree_triangle (q l:ℕ) (e:q+l≤3) : spectrum 3 q l=proposed 3 q l :=
  finite_three pThree_certificate q l e

theorem pFive_triangle (q l:ℕ) (e:q+l≤3) : spectrum 5 q l=proposed 5 q l :=
  finite_three pFive_certificate q l e

/-- The spin-six leading and all three subtracted radial rows on the
new outer diagonal. Spin labels here are *half* the physical spin. -/
theorem pThree_diagonal :
    spectrum 3 0 3=13/7 ∧ spectrum 3 1 2=115/21 ∧
    spectrum 3 2 1=4115/399 ∧ spectrum 3 3 0=8695/1071 := by
  repeat' apply And.intro
  all_goals rw [pThree_triangle _ _ (by decide)];norm_num [proposed,thirdPrimary]

theorem pFive_diagonal :
    spectrum 5 0 3=65/28 ∧ spectrum 5 1 2=7124/625 ∧
    spectrum 5 2 1=87307/2875 ∧ spectrum 5 3 0=3193416/100625 := by
  repeat' apply And.intro
  all_goals rw [pFive_triangle _ _ (by decide)];norm_num [proposed,thirdPrimary]

/-- Two genuine finite shell values of the charge-converted third
stencil, before the high-shell limit is taken. -/
theorem finite_shells : finiteCFT 0=8000/1323 ∧ finiteCFT 1=142848/29645 := by
  unfold finiteCFT converted
  simp only [MellinOddKKChargeValuation.oddCharge]
  norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,zero_add,
    Nat.reduceAdd,add_zero,show (2:ℚ)+3=5 by norm_num]
  rw [pThree_diagonal.2.2.2,pFive_diagonal.2.2.2]
  norm_num [H1,H2,thresholdStep,contactStep]

#print axioms pThree_diagonal
#print axioms finite_shells
end AdS4CFT3.MellinOddKKThirdPhysicalSlices
