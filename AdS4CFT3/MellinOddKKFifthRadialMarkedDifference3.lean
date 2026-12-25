import AdS4CFT3.MellinOddKKFifthRadialMarkedData
/-! Exact original order-3 marked finite difference at radial depth five. -/
namespace AdS4CFT3.MellinOddKKFifthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem diff3 (A J:ℚ):momentNumerator A J 3=diffNum A J 3:=by
  norm_num [momentNumerator,diffNum,poch,sum_range_succ,Nat.choose]
  ring

#print axioms diff3
end
end AdS4CFT3.MellinOddKKFifthRadialMarkedData
