import AdS4CFT3.MellinOddKKSeventhSparseSourceContract
/-!
# Three independently evaluated high-spin Ward residues at external charge 47

The leading, first- and second-radial lifts tested here are outside
their old fitted spin bands. The computations do not reread old
sixth-shell receipt nodes: those spectra enter only as stated inputs
to the final outward triangular substitution. No lower-spin seventh
cell is assumed or claimed at this charge.
-/
namespace AdS4CFT3.MellinOddKKSeventhSpinCharge47
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSixthTriangle (table)
open MellinOddKKSeventhSpinCandidates (candidate sourceTest)
set_option maxHeartbeats 180000000
set_option maxRecDepth 220000

theorem spin14:sourceTest 47 0 7:=by decide +kernel
theorem spin12:sourceTest 47 1 6:=by decide +kernel
theorem spin10:sourceTest 47 2 5:=by decide +kernel

theorem restored (older:∀ i j,i+j≤6→spectrum 47 i j=table 47 i j)
    {q l:ℕ} (d:q+l≤7) (r:q≤2):spectrum 47 q l=candidate 47 q l :=by
  apply MellinOddKKSeventhSparseSourceContract.frontier (p:=47) _ spin14 spin12 spin10 d r
  norm_num only [Nat.cast_ofNat];exact older

theorem measured_second (older:∀ i j,i+j≤6→spectrum 47 i j=table 47 i j):
    2*spectrum 47 2 5=MellinOddKKSecondSpinTransfer.transfer 10 47 *
      MellinOddKKSeventhSpinCandidates.lead 47 10 :=by
  rw [restored older (by decide) (by decide)]
  exact (mul_comm (2:ℚ) _).trans (div_mul_cancel₀ _ (by norm_num : (2:ℚ)≠0))
#print axioms restored
end AdS4CFT3.MellinOddKKSeventhSpinCharge47
