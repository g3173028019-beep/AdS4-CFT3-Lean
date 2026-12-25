import AdS4CFT3.MellinOddKKFifthRadialMarkedData
/-! Exact original order-1 marked finite difference at radial depth five. -/
namespace AdS4CFT3.MellinOddKKFifthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem diff1 (A J:ℚ):momentNumerator A J 1=diffNum A J 1:=by
  norm_num [momentNumerator,diffNum,poch,sum_range_succ,Nat.choose]
  ring

#print axioms diff1
end
end AdS4CFT3.MellinOddKKFifthRadialMarkedData
