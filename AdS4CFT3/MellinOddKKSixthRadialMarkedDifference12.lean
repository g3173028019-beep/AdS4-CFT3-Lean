import AdS4CFT3.MellinOddKKSixthRadialMarkedData
/-! Exact original order-12 marked finite difference at radial depth six. -/
namespace AdS4CFT3.MellinOddKKSixthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem diff12 (A J:ℚ):momentNumerator A J 12=diffNum A J 12:=by
  norm_num [momentNumerator,diffNum,poch,sum_range_succ,Nat.choose]
  ring

#print axioms diff12
end
end AdS4CFT3.MellinOddKKSixthRadialMarkedData
