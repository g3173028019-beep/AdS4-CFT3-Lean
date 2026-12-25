import AdS4CFT3.MellinOddKKFifthRadialMarkedData
/-! Exact original order-6 marked finite difference at radial depth five. -/
namespace AdS4CFT3.MellinOddKKFifthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem diff6 (A J:ℚ):momentNumerator A J 6=diffNum A J 6:=by
  norm_num [momentNumerator,diffNum,poch,sum_range_succ,Nat.choose]
  ring

#print axioms diff6
end
end AdS4CFT3.MellinOddKKFifthRadialMarkedData
