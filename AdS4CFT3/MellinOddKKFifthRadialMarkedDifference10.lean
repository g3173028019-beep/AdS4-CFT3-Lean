import AdS4CFT3.MellinOddKKFifthRadialMarkedData
/-! Exact original order-10 marked finite difference at radial depth five. -/
namespace AdS4CFT3.MellinOddKKFifthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem diff10 (A J:ℚ):momentNumerator A J 10=diffNum A J 10:=by
  norm_num [momentNumerator,diffNum,poch,sum_range_succ,Nat.choose]
  ring

#print axioms diff10
end
end AdS4CFT3.MellinOddKKFifthRadialMarkedData
