import AdS4CFT3.M2AllRankProtectedStressEightSlotFullBox
import AdS4CFT3.M2AllRankProtectedStressRelativeFourSpinorSpectrum
/-! The original literal eight-slot source now enters the actual normalized
stress readout and its exact Ward projection. The center-subtracted
source is literally the same full Wick total less the exact independent
unit center correction, not a replacement arbitrary tensor. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot
open Finset Oscillatory M2AllRankOrdered M2FIRankTwo.Ordered M2AllRankProtectedStressBounds
variable {N:ℕ}

theorem actual_literal_readout (y:Fin 4→Spinor):
    normalized 0 (fun x:Vec N=>fullOrdered x stressNetwork y)=fullBoxReadout N y:=by
  unfold fullBoxReadout
  simp_rw [full_ordered_box]

theorem center_subtraction_literal (x:Vec N) (i:Fin N) (y:Fin 4→Spinor):
    relativeFourPointSewings x i y=fullOrdered x stressNetwork y-
      (boxCycle x y (i,i)+((quadraticWick x:ℂ)^2-(relativeMoment x i 1:ℂ)^2)*traceFlavor y):=by
  rw [full_ordered_box,fourPointSewings,disconnectedBoxes,remove_center_cycle x y i]
  unfold relativeFourPointSewings
  ring

end AdS4CFT3.M2AllRankProtectedStressEightSlot
