import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryMissingRow1Actual
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryMissingRow1Polynomial
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryMissingRow1
open MellinOddKKFifthRadialChargeFivePrimaryBalanceData
noncomputable section
theorem row_clear {J:ℚ} (H:0≤J):
    den J*(term15 J)=num15 J*factor15 J:=by
  rw [row]
  simpa only [den,num15,factor15] using cleared J H
#print axioms row_clear
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryMissingRow1
