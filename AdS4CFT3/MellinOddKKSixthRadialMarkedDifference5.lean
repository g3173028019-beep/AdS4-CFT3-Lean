import AdS4CFT3.MellinOddKKSixthRadialMarkedData
/-! Exact original order-5 marked finite difference at radial depth six. -/
namespace AdS4CFT3.MellinOddKKSixthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem diff5 (A J:ℚ):momentNumerator A J 5=diffNum A J 5:=by
  norm_num [momentNumerator,diffNum,poch,sum_range_succ,Nat.choose]
  ring

#print axioms diff5
end
end AdS4CFT3.MellinOddKKSixthRadialMarkedData
