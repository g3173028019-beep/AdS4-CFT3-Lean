import AdS4CFT3.MellinOddRRAllOddSeventhCompactTreeResidue
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryData
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryData
/-! Exact named candidate specializations of the compact tree theorem.
This large-import wrapper is separate from the pure compact core. -/
namespace AdS4CFT3.MellinOddRRAllOddSeventhCompactTreeGains
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKAllDepthRelativePrimary (gain headRatio)
noncomputable section
theorem p3_gain_iff (l:ℕ):
    gain 3 6 l=MellinOddKKSixthRadialChargeThreePrimaryData.gain (2*l:ℕ) ↔
      residue 3 6 l=headRatio 3 6 (2*l)*MellinOddKKSixthRadialChargeThreePrimaryData.gain (2*l:ℕ):=
  gain_iff 3 6 l (by norm_num) _

theorem p5_gain_iff (l:ℕ):
    gain 5 5 l=MellinOddKKFifthRadialChargeFivePrimaryData.gain (2*l:ℕ) ↔
      residue 5 5 l=headRatio 5 5 (2*l)*MellinOddKKFifthRadialChargeFivePrimaryData.gain (2*l:ℕ):=
  gain_iff 5 5 l (by norm_num) _

theorem p3_actual_given (l:ℕ)
    (E:residue 3 6 l=headRatio 3 6 (2*l)*MellinOddKKSixthRadialChargeThreePrimaryData.gain (2*l:ℕ)):
    spectrum 3 6 l=spectrum 3 0 l*MellinOddKKSixthRadialChargeThreePrimaryData.gain (2*l:ℕ):=by
  rw [MellinOddKKAllDepthRelativePrimary.actual 3 6 l (by norm_num),(p3_gain_iff l).2 E]

theorem p5_actual_given (l:ℕ)
    (E:residue 5 5 l=headRatio 5 5 (2*l)*MellinOddKKFifthRadialChargeFivePrimaryData.gain (2*l:ℕ)):
    spectrum 5 5 l=spectrum 5 0 l*MellinOddKKFifthRadialChargeFivePrimaryData.gain (2*l:ℕ):=by
  rw [MellinOddKKAllDepthRelativePrimary.actual 5 5 l (by norm_num),(p5_gain_iff l).2 E]

end
end AdS4CFT3.MellinOddRRAllOddSeventhCompactTreeGains
