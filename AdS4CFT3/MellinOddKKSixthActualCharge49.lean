import AdS4CFT3.MellinOddKKSixthFullCharge49
import AdS4CFT3.MellinOddKKSixthArchiveInputs
/-! # Historical source instantiation for the actual 28-cell p=49 slice -/
namespace AdS4CFT3.MellinOddKKSixthActualCharge49
theorem all (i j:ℕ) (d:i+j≤6):
    MellinOddKKChargeReadout.spectrum 49 i j=MellinOddKKSixthTriangle.table 49 i j :=
  MellinOddKKSixthFullCharge49.actual (MellinOddKKSixthArchiveInputs.known (by norm_num)) i j d
theorem scalar:MellinOddKKChargeReadout.spectrum 49 6 0=496427358215400592/19468824375 :=
  MellinOddKKSixthFullCharge49.scalar (MellinOddKKSixthArchiveInputs.known (by norm_num))
end AdS4CFT3.MellinOddKKSixthActualCharge49
