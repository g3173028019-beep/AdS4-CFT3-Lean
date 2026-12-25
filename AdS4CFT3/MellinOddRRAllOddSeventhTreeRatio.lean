import AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioGivenGains
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryGain
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryGain
/-! Original unconditional endpoint: instantiate both actual independently
derived tree gains; the shared normalization proof is in GivenGains. -/
namespace AdS4CFT3.MellinOddRRAllOddSeventhTreeRatio
open MellinOddRRAllOddTreeCut (prediction)
open MellinOddRRAllOddSeventhTreeRatioData (ratio)
noncomputable section

theorem actual (l:ℕ):prediction 6 l=prediction 0 l*ratio (2*l:ℕ):=
  actual_given l (MellinOddKKSixthRadialChargeThreePrimaryGain.actual l)
    (MellinOddKKFifthRadialChargeFivePrimaryGain.actual l)

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddSeventhTreeRatio
