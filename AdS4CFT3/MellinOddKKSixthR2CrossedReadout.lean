import AdS4CFT3.MellinOddKKSixthR2PhysicalSource
import AdS4CFT3.MellinOddKKDoubleRadialContourTransfer
import AdS4CFT3.MellinOddKKSecondRadialChargeLaw
/-!
# Physical two-radial charge readout through spin eight

The Ward mesh added at q=2,J=8 is not a bare integral: the previous
all-charge ancestors are subtracted before the independent crossed
normalization is restored. Both radial transfers are now physical on
the whole displayed spin band, not just on the two finite p slices.
-/
namespace AdS4CFT3.MellinOddKKSixthR2CrossedReadout
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKPrimaryExactProfile (C)
open MellinOddKKConnectedGammaObstruction (Covers)
open MellinOddKKSecondRadialChargeLaw (drift dip)
open MellinOddKKConnectedChargeLimit (offset)

theorem cover {l:ℕ} (d:l≤4):Covers 2 l := by
  intro b q h
  exact MellinOddKKSixthR2PhysicalSource.all_prefix (MellinOddKKResolvedMixingInvariants.regular b) (by omega) h

theorem signed (b:ℕ) {l:ℕ} (d:l≤4):
    C b 0*spectrum (oddCharge b) 1 l=C b (2*l)*MellinOddKKFirstRadialSpinTransfer.transfer (2*(l:ℚ)) (oddCharge b) ∧
    2*(C b 0*spectrum (oddCharge b) 2 l)=C b (2*l)*MellinOddKKSecondSpinTransfer.transfer (2*(l:ℚ)) (oddCharge b) :=
  MellinOddKKDoubleRadialContourTransfer.signed (MellinOddKKResolvedMixingInvariants.regular b)
    (MellinOddKKCrossedContourThreshold.contour_ne b 0) d (MellinOddKKSixthSpinTwelveRay.complete_spin b l (by omega))
    (cover d b)

theorem excess_bound {l:ℕ} (d:l≤4) (b:ℕ):0<drift l b ∧ drift l b<(offset 2 l:ℝ) :=
  MellinOddKKSecondRadialChargeLaw.finite_bounds d (cover d) b

theorem dips {l:ℕ} (d:l≤4) (b:ℕ):
    (drift l (b+1)<drift l b ↔ dip l b) ∧ (drift l b<drift l (b+1) ↔ ¬dip l b) :=
  MellinOddKKSecondRadialChargeLaw.physical_step d (cover d) b
end AdS4CFT3.MellinOddKKSixthR2CrossedReadout
