import AdS4CFT3.MellinOddKKSixthRadialMarkedData
/-! Exact original order-7 marked finite difference at radial depth six. -/
namespace AdS4CFT3.MellinOddKKSixthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem diff7 (A J:ℚ):momentNumerator A J 7=diffNum A J 7:=by
  norm_num [momentNumerator,diffNum,poch,sum_range_succ,Nat.choose]
  ring

#print axioms diff7
end
end AdS4CFT3.MellinOddKKSixthRadialMarkedData
