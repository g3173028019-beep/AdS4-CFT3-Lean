import AdS4CFT3.MellinOddKKTwist29Charge15Spectrum
import AdS4CFT3.MellinOddKKTwist29Charge13Spectrum
import AdS4CFT3.MellinOddKKTwist29Charge11Spectrum
import AdS4CFT3.MellinOddKKTwist29Charge9Spectrum
import AdS4CFT3.MellinOddKKTwist29Charge7Spectrum
import AdS4CFT3.MellinOddKKTwist29Charge5Spectrum
import AdS4CFT3.MellinOddKKTwist29Charge3Spectrum
import AdS4CFT3.MellinOddKKTwist29Measure
/-! Exact actual τ29 mixed scalar cut after original normalized/absolute row attachment.
The same independent original tree/loop definitions and finite charge
detectors are used. All newly measured source entries enter through
their physical spectrum theorem, consuming only explicit old inputs.
-/
namespace AdS4CFT3.MellinOddKKTwist29ActualOptical
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKFiniteTwistCutFrame (tree loop charge)
open MellinOddKKTwist27SpectrumResumed (Earlier SavedRows)
open MellinOddKKTwist27NewRowsResumed (SavedPieces)
open MellinOddKKTwist29Charge15Spectrum (Higher)
open MellinOddKKTwist29NormalizedP3ArchivedConversionBridge (SavedConversion)
open MellinOddKKTwist29Measure (readout scalar mass share loopValue)
open MellinOddKKFastClosedTower (evaluate)
noncomputable section

theorem source (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (C:SavedConversion) (high:Higher) {b:ℕ} (B:b≤13):
    spectrum (oddCharge b) (13-b) 0=scalar b (13-b):=by
  unfold scalar readout
  by_cases E0:b=0
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge3Spectrum.physical old saved pieces C _ _ (by decide)
  by_cases E1:b=1
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge5Spectrum.physical old saved pieces _ _ (by decide)
  by_cases E2:b=2
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge7Spectrum.physical old saved _ _ (by decide)
  by_cases E3:b=3
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge9Spectrum.physical old saved _ _ (by decide)
  by_cases E4:b=4
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge11Spectrum.physical old saved _ _ (by decide)
  by_cases E5:b=5
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge13Spectrum.physical old saved _ _ (by decide)
  by_cases E6:b=6
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist29Charge15Spectrum.physical high _ _ (by decide)
  rw [ite_eq_right E0, ite_eq_right E1, ite_eq_right E2, ite_eq_right E3, ite_eq_right E4, ite_eq_right E5, ite_eq_right E6]
  exact high b (by omega) B _ _ (by omega)

theorem actual_mass (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (C:SavedConversion) (high:Higher) {b:ℕ} (B:b≤13):
    tree (fun c q=>spectrum (oddCharge c) q 0) 13 b=mass b:=by
  rw [←MellinOddKKTwist29Measure.entries ⟨b,by omega⟩]
  unfold tree
  dsimp only
  rw [source old saved pieces C high B]

theorem cut (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (C:SavedConversion) (high:Higher):
    (∑b∈range 14,tree (fun c q=>spectrum (oddCharge c) q 0) 13 b)=loop 13:=by
  rw [MellinOddKKTwist29Measure.loop_exact,←MellinOddKKTwist29Measure.total]
  apply sum_congr rfl
  intro b hb
  exact actual_mass old saved pieces C high (by have:=mem_range.mp hb;omega)

theorem exact_cut (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (C:SavedConversion) (high:Higher):
    (∑b∈range 14,tree (fun c q=>spectrum (oddCharge c) q 0) 13 b)=7410111787410938194732932096000000/584803025179:=by
  rw [cut old saved pieces C high,MellinOddKKTwist29Measure.loop_exact]
  rfl

theorem detectors (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (C:SavedConversion) (high:Higher) (F:ℚ→ℚ):
    (∑b∈range 14,tree (fun c q=>spectrum (oddCharge c) q 0) 13 b*F (charge 13 b))=
      loop 13*∑b∈range 14,share b*F (charge 13 b):=by
  rw [MellinOddKKTwist29Measure.loop_exact,←MellinOddKKTwist29Measure.mass_total]
  apply sum_congr rfl
  intro b hb
  rw [actual_mass old saved pieces C high (by have:=mem_range.mp hb;omega)]

theorem computed_cut (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (C:SavedConversion) (high:Higher):
    (∑b∈range 14,tree (fun c q=>evaluate (2*c+3) q 0) 13 b)=loop 13:=by
  rw [←cut old saved pieces C high]
  apply sum_congr rfl
  intro b hb
  unfold tree
  dsimp only
  have E:evaluate (2*b+3) (13-b) 0=spectrum (oddCharge b) (13-b) 0:=by
    rw [MellinOddKKFastClosedTower.actual (2*b+3) (by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) b])]
    congr 2
    unfold oddCharge
    push_cast
    ring
  rw [E]
#print axioms cut
#print axioms exact_cut
#print axioms detectors
#print axioms computed_cut
end
end AdS4CFT3.MellinOddKKTwist29ActualOptical
