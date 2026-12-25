import AdS4CFT3.MellinOddKKSixthFullCharge5
import AdS4CFT3.MellinOddKKSixthArchiveInputs
/-! # Historical source instantiation for the actual 28-cell p=5 slice -/
namespace AdS4CFT3.MellinOddKKSixthActualCharge5
theorem all (i j:ℕ) (d:i+j≤6):
    MellinOddKKChargeReadout.spectrum 5 i j=MellinOddKKSixthTriangle.table 5 i j :=
  MellinOddKKSixthFullCharge5.actual (MellinOddKKSixthArchiveInputs.known (by norm_num)) i j d
theorem scalar:MellinOddKKChargeReadout.spectrum 5 6 0=24712361347/118915225 :=
  MellinOddKKSixthFullCharge5.scalar (MellinOddKKSixthArchiveInputs.known (by norm_num))
end AdS4CFT3.MellinOddKKSixthActualCharge5
