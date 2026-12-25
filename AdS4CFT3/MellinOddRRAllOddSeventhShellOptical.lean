import AdS4CFT3.MellinOddRRAllOddSeventhShellOpticalGivenGains
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryGain
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryGain
import AdS4CFT3.MellinOddRRAllOddSeventhTreeRatio
/-! Original unconditional seventh physical optical endpoint.
The two identified actual tree primary gains are both instantiated,
not assumed. Original exact theorem names/statements remain. -/
namespace AdS4CFT3.MellinOddRRAllOddSeventhShellOptical
open MellinOddRRAllOddPrimaryRecurrence (solve)
open MellinOddRRAllOddTreeCut (prediction)
noncomputable section

theorem seventh (l:ℕ):solve 6 l=prediction 6 l:=
  seventh_given l (MellinOddKKSixthRadialChargeThreePrimaryGain.actual l)
    (MellinOddKKFifthRadialChargeFivePrimaryGain.actual l)

theorem physical (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g) (l:ℕ):
    ((((g 0 l=prediction 0 l ∧ g 1 l=prediction 1 l ∧ g 2 l=prediction 2 l) ∧ g 3 l=prediction 3 l) ∧
      g 4 l=prediction 4 l) ∧ g 5 l=prediction 5 l) ∧ g 6 l=prediction 6 l:=
  physical_given g E l (MellinOddKKSixthRadialChargeThreePrimaryGain.actual l)
    (MellinOddKKFifthRadialChargeFivePrimaryGain.actual l)

#print axioms seventh
#print axioms physical
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellOptical
