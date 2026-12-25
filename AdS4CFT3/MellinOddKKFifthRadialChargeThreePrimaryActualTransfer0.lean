import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
/-!
# Actual original charge-3, inward-5 physical absolute residue

The original projected physical recurrence attaches every
independently verified Ward ancestor, at its true shifted spin.
No primary value at this inward order is assumed.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKRelativePhysicalTransfer (factored relative)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFifthRadialChargeThreePrimaryData
open MellinOddKKThirdRadialRelativeClosed
noncomputable section

attribute [local irreducible] transfer head₀ MellinOddKKFifthRadialChargeThreeAllWaves.W

theorem transfer0 (k l:ℕ) (K:k≤5):
    transfer 3 0 (2*(l+k)) 5 (2*l)=head₀ 3 0 (2*(l+k))*wave (2*(l+k):ℕ) 0 k:=by
  have A:a₀ (3:ℚ)+(0:ℕ)=7/2:=by norm_num [a₀]
  have T:transfer 3 0 (2*(l+k)) 5 (2*((l+k)-k))=
      head₀ 3 0 (2*(l+k))*MellinOddKKFifthRadialChargeThreeAllWaves.W (2*(l+k):ℕ) k:=
    MellinOddKKFifthRadialChargeThreeAllWaves.actual 3 0 (l+k) k (by norm_num) A K (by omega)
  have C:l=(l+k)-k:=by omega
  have L:=congrArg (fun n:ℕ=>transfer 3 0 (2*(l+k)) 5 (2*n)) C
  exact L.trans T

#print axioms transfer0

end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
