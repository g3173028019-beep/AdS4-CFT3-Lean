import AdS4CFT3.MellinOddKKFourthRadialMarkedData
/-! Exact original order-3 marked finite difference at radial depth four. -/
namespace AdS4CFT3.MellinOddKKFourthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem diff3 (A J:ℚ):momentNumerator A J 3=diffNum A J 3:=by
  norm_num [momentNumerator,diffNum,poch,sum_range_succ,Nat.choose]
  all_goals ring

#print axioms diff3
end
end AdS4CFT3.MellinOddKKFourthRadialMarkedData
