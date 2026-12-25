import AdS4CFT3.MellinOddKKTwist27Charge13Spectrum
import AdS4CFT3.MellinOddKKTwist27Charge11Spectrum
import AdS4CFT3.MellinOddKKTwist27Charge9Spectrum
import AdS4CFT3.MellinOddKKTwist27Charge7Spectrum
import AdS4CFT3.MellinOddKKTwist27Charge5Spectrum
import AdS4CFT3.MellinOddKKTwist27Charge3Spectrum
import AdS4CFT3.MellinOddKKTwist27Measure
import AdS4CFT3.MellinOddKKComputedOpticalFrame
/-!
# Complete actual τ=27 mixed scalar optical comparison

Every newly needed charge triangle is derived from the original
Ward source. Remaining high-charge spectra use explicit archive
evidence. The absolute Einstein×R⁴/free weights and independent
original ACR cut give equality, plus all finite-charge detectors.
-/
namespace AdS4CFT3.MellinOddKKTwist27ActualOptical
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFiniteTwistCutFrame (tree loop charge)
open MellinOddKKHigherOddArchive (Archive)
open MellinOddKKTwentyThreeActualOptical (truth)
open MellinOddKKTwist27Measure (readout scalar mass share loopValue)

theorem source (old:Archive) {b:ℕ} (B:b≤12):
    truth b (12-b)=scalar b (12-b):=by
  unfold truth scalar readout
  by_cases E0:b=0
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist27Charge3Spectrum.physical old _ _ (by decide)
  by_cases E1:b=1
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist27Charge5Spectrum.physical old _ _ (by decide)
  by_cases E2:b=2
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist27Charge7Spectrum.physical old _ _ (by decide)
  by_cases E3:b=3
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist27Charge9Spectrum.physical old _ _ (by decide)
  by_cases E4:b=4
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist27Charge11Spectrum.physical old _ _ (by decide)
  by_cases E5:b=5
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist27Charge13Spectrum.physical old _ _ (by decide)
  rw [ite_eq_right E0, ite_eq_right E1, ite_eq_right E2, ite_eq_right E3, ite_eq_right E4, ite_eq_right E5]
  exact old.sixth b _ _ (by omega)

theorem actual_mass (old:Archive) {b:ℕ} (B:b≤12):
    tree truth 12 b=mass b:=by
  rw [←MellinOddKKTwist27Measure.entries ⟨b,by omega⟩]
  unfold tree
  rw [source old B]

theorem cut (old:Archive):∑b∈range 13,tree truth 12 b=loop 12:=by
  rw [MellinOddKKTwist27Measure.loop_exact,←MellinOddKKTwist27Measure.total]
  apply sum_congr rfl
  intro b hb
  exact actual_mass old (by have:=mem_range.mp hb;omega)

theorem detectors (old:Archive) (f:ℚ→ℚ):
    (∑b∈range 13,tree truth 12 b*f (charge 12 b))=
      loop 12*∑b∈range 13,share b*f (charge 12 b):=by
  rw [MellinOddKKTwist27Measure.loop_exact,←MellinOddKKTwist27Measure.mass_total]
  apply sum_congr rfl;intro b hb
  rw [actual_mass old (by have:=mem_range.mp hb;omega)]

theorem computed_cut (old:Archive):MellinOddKKComputedOpticalFrame.difference 12=0:=by
  rw [MellinOddKKComputedOpticalFrame.criterion]
  exact cut old

#print axioms cut
#print axioms detectors
#print axioms computed_cut

end AdS4CFT3.MellinOddKKTwist27ActualOptical
