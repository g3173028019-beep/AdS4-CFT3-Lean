import AdS4CFT3.MellinOddKKFifthRadialMarkedData
/-! Exact original order-2 marked finite difference at radial depth five. -/
namespace AdS4CFT3.MellinOddKKFifthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem diff2 (A J:ℚ):momentNumerator A J 2=diffNum A J 2:=by
  norm_num [momentNumerator,diffNum,poch,sum_range_succ,Nat.choose]
  ring

#print axioms diff2
end
end AdS4CFT3.MellinOddKKFifthRadialMarkedData
