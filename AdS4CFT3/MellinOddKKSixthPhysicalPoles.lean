import AdS4CFT3.MellinOddKKSixthSharedDenominator
/-! # Common charge-plane poles for the four remaining sixth-shell channels.
Multiplicity is retained: a repeated affine pole contributes two factors.
No candidate numerator is supplied by this list. -/
namespace AdS4CFT3.MellinOddKKSixthPhysicalPoles
open MellinChargeFactoredPoles (Roots last)
def poles:ℕ→Roots
  | 3=>↑([-27, -26, -25, -24, -23, -22, -21, -19, -35 / 2, -17, -33 / 2, -31 / 2, -15, -29 / 2, -14, -14, -27 / 2, -13, -25 / 2, -12, -12, -23 / 2, -11, -21 / 2, -10, -10, -19 / 2, -9, -17 / 2, -15 / 2, -7, -13 / 2, -11 / 2, -5, -9 / 2, -7 / 2] : List ℚ)
  | 4=>↑([-27, -26, -25, -24, -23, -22, -21, -20, -19, -37 / 2, -35 / 2, -17, -33 / 2, -31 / 2, -15, -29 / 2, -14, -14, -27 / 2, -13, -25 / 2, -12, -12, -23 / 2, -11, -21 / 2, -19 / 2, -9, -17 / 2, -15 / 2, -7, -13 / 2, -11 / 2, -5, -9 / 2, -7 / 2] : List ℚ)
  | 5=>↑([-27, -26, -25, -24, -23, -22, -21, -20, -39 / 2, -19, -37 / 2, -18, -35 / 2, -17, -33 / 2, -31 / 2, -15, -29 / 2, -14, -14, -27 / 2, -13, -25 / 2, -23 / 2, -11, -21 / 2, -19 / 2, -9, -17 / 2, -15 / 2, -7, -13 / 2, -11 / 2, -5, -9 / 2, -7 / 2] : List ℚ)
  | 6=>↑([-27, -26, -25, -24, -23, -22, -21, -41 / 2, -20, -39 / 2, -19, -37 / 2, -18, -35 / 2, -17, -33 / 2, -16, -31 / 2, -15, -29 / 2, -27 / 2, -13, -25 / 2, -23 / 2, -11, -21 / 2, -19 / 2, -9, -17 / 2, -15 / 2, -7, -13 / 2, -11 / 2, -5, -9 / 2, -7 / 2] : List ℚ)
  | _=>0
end AdS4CFT3.MellinOddKKSixthPhysicalPoles
