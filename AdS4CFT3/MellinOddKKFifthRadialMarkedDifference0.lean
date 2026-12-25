import AdS4CFT3.MellinOddKKFifthRadialMarkedData
/-! Exact original order-0 marked finite difference at radial depth five. -/
namespace AdS4CFT3.MellinOddKKFifthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem diff0 (A J:ℚ):momentNumerator A J 0=diffNum A J 0:=by
  norm_num [momentNumerator,diffNum,poch,sum_range_succ,Nat.choose]
  ring

#print axioms diff0
end
end AdS4CFT3.MellinOddKKFifthRadialMarkedData
