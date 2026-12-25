import AdS4CFT3.MellinOddKKTwist25Charge11Spectrum
import AdS4CFT3.MellinOddKKTwist25Charge9Spectrum
import AdS4CFT3.MellinOddKKTwist25Charge7Spectrum
import AdS4CFT3.MellinOddKKTwist25Charge5Spectrum
import AdS4CFT3.MellinOddKKTwist25Charge3Spectrum
import AdS4CFT3.MellinOddKKTwist25Measure
import AdS4CFT3.MellinOddKKComputedOpticalFrame
/-!
# Complete actual τ=25 mixed scalar optical comparison

Every newly needed charge triangle is derived from the original
Ward source. Remaining high-charge spectra use explicit archive
evidence. The absolute Einstein×R⁴/free weights and independent
original ACR cut give equality, plus all finite-charge detectors.
-/
namespace AdS4CFT3.MellinOddKKTwist25ActualOptical
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFiniteTwistCutFrame (tree loop charge)
open MellinOddKKHigherOddArchive (Archive)
open MellinOddKKTwentyThreeActualOptical (truth)
open MellinOddKKTwist25Measure (readout scalar mass share loopValue)

theorem source (old:Archive) {b:ℕ} (B:b≤11):
    truth b (11-b)=scalar b (11-b):=by
  unfold truth scalar readout
  by_cases E0:b=0
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist25Charge3Spectrum.physical old _ _ (by decide)
  by_cases E1:b=1
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist25Charge5Spectrum.physical old _ _ (by decide)
  by_cases E2:b=2
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist25Charge7Spectrum.physical old _ _ (by decide)
  by_cases E3:b=3
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist25Charge9Spectrum.physical old _ _ (by decide)
  by_cases E4:b=4
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist25Charge11Spectrum.physical old _ _ (by decide)
  rw [ite_eq_right E0, ite_eq_right E1, ite_eq_right E2, ite_eq_right E3, ite_eq_right E4]
  exact old.sixth b _ _ (by omega)

theorem actual_mass (old:Archive) {b:ℕ} (B:b≤11):
    tree truth 11 b=mass b:=by
  rw [←MellinOddKKTwist25Measure.entries ⟨b,by omega⟩]
  unfold tree
  rw [source old B]

theorem cut (old:Archive):∑b∈range 12,tree truth 11 b=loop 11:=by
  rw [MellinOddKKTwist25Measure.loop_exact,←MellinOddKKTwist25Measure.total]
  apply sum_congr rfl
  intro b hb
  exact actual_mass old (by have:=mem_range.mp hb;omega)

theorem detectors (old:Archive) (f:ℚ→ℚ):
    (∑b∈range 12,tree truth 11 b*f (charge 11 b))=
      loop 11*∑b∈range 12,share b*f (charge 11 b):=by
  rw [MellinOddKKTwist25Measure.loop_exact,←MellinOddKKTwist25Measure.mass_total]
  apply sum_congr rfl;intro b hb
  rw [actual_mass old (by have:=mem_range.mp hb;omega)]

theorem computed_cut (old:Archive):MellinOddKKComputedOpticalFrame.difference 11=0:=by
  rw [MellinOddKKComputedOpticalFrame.criterion]
  exact cut old

#print axioms cut
#print axioms detectors
#print axioms computed_cut

end AdS4CFT3.MellinOddKKTwist25ActualOptical
