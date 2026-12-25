import AdS4CFT3.MellinOddKKSixthRadialMarkedData
/-! Exact original order-11 marked finite difference at radial depth six. -/
namespace AdS4CFT3.MellinOddKKSixthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem diff11 (A J:ℚ):momentNumerator A J 11=diffNum A J 11:=by
  norm_num [momentNumerator,diffNum,poch,sum_range_succ,Nat.choose]
  ring

#print axioms diff11
end
end AdS4CFT3.MellinOddKKSixthRadialMarkedData
