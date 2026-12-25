import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryActualSource
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryActualHeads
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryActualTransfer
import AdS4CFT3.MellinOddKKUniversalPhysicalResidueAssembly
/-! Actual original absolute inward-4 physical tree residual at p=7, independently of the optical loop. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKFourthRadialChargeSevenPrimaryData
noncomputable section

theorem ancestor_contribution (i k l:ℕ) (I:i≤3) (K:k≤4-i):
    entry 7 4 l i (l+k)=weight (11/2) (2*l)*ancestor (2*l:ℕ) i k:=by
  exact MellinOddKKUniversalPhysicalResidueAssembly.ancestor_exact 7 4 l i k
    (by norm_num:0<(11/2:ℚ)) older wave (oldHead i (l+k) I) (actualTransfer i k l I K)

theorem actualResidual (l:ℕ):
    spectrum 7 4 l=weight (11/2) (2*l)*residue (2*l:ℕ)/head₀ 7 4 (2*l):=by
  have E:=MellinOddKKUniversalPhysicalResidueAssembly.physical 7 4 l (by norm_num)
    (by norm_num:0<(11/2:ℚ)) raw older wave (source l)
    (fun i I k K=>oldHead i (l+k) (by have:=mem_range.mp I;omega))
    (fun i I k K=>actualTransfer i k l (by have:=mem_range.mp I;omega) (by have:=mem_range.mp K;omega))
  exact E

#print axioms ancestor_contribution
#print axioms actualResidual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryActual
