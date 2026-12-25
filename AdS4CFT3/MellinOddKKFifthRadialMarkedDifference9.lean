import AdS4CFT3.MellinOddKKFifthRadialMarkedData
/-! Exact original order-9 marked finite difference at radial depth five. -/
namespace AdS4CFT3.MellinOddKKFifthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem diff9 (A J:ℚ):momentNumerator A J 9=diffNum A J 9:=by
  norm_num [momentNumerator,diffNum,poch,sum_range_succ,Nat.choose]
  ring

#print axioms diff9
end
end AdS4CFT3.MellinOddKKFifthRadialMarkedData
