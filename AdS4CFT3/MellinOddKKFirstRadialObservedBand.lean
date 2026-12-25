import AdS4CFT3.MellinOddKKSixthFirstRadialRay
import AdS4CFT3.MellinOddKKFirstRadialTransferTable
import AdS4CFT3.MellinOddKKFirstRadialWindows
/-! # Attaching the six first-radial transfers to measured 22pp primaries
Historical import adapter; the common algebraic formula and charge
windows are certified separately without replaying archived nodes.
The bound l≤5 is part of every observed conclusion. -/
namespace AdS4CFT3.MellinOddKKFirstRadialObservedBand
open Filter
open scoped Topology
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFirstRadialSpinTransfer (transfer)
open MellinOddKKFirstRadialWindows (bit)
open MellinOddKKPhysicalBlockRecovery (Expansion recovery)
theorem measured {p:ℚ} (hp:1<p) {l:ℕ} (h:l≤5) :
    spectrum p 1 l/spectrum p 0 l=transfer (2*(l:ℚ)) p := by
  rw [MellinOddKKSixthFirstRadialRay.all_prefix hp (q:=1) (l:=l) (by omega) le_rfl,
    MellinOddKKSixthFirstRadialRay.all_prefix hp (q:=0) (l:=l) (by omega) (by decide)]
  exact MellinOddKKFirstRadialTransferTable.same_spin_ratio hp h
theorem expansion {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g) {l:ℕ} (s:l≤5) :
    g 1 l/g 0 l=(transfer (2*(l:ℚ)) p:ℝ) := by
  rw [recovery hp H,recovery hp H,←Rat.cast_div,measured hp s]
theorem crossed {b l:ℕ} (h:l≤5) :
    (oddCharge b < spectrum (oddCharge b) 1 l / spectrum (oddCharge b) 0 l ↔ bit l b) ∧
    (spectrum (oddCharge b) 1 l / spectrum (oddCharge b) 0 l < oddCharge b ↔ ¬bit l b) := by
  rw [measured (MellinOddKKResolvedMixingInvariants.regular b) h]
  exact ⟨MellinOddKKFirstRadialWindows.positive_iff h,MellinOddKKFirstRadialWindows.negative_iff h⟩
theorem intercept {l:ℕ} (s:l≤5) :
    Tendsto (fun p:ℚ=>spectrum p 1 l/spectrum p 0 l-p) atTop (𝓝 (-1/(2*(2*(2*(l:ℚ))+3)))) := by
  apply (MellinOddKKFirstRadialSpinTransfer.sharp_limit (J:=2*(l:ℚ)) (by positivity)).congr'
  filter_upwards [eventually_gt_atTop (1:ℚ)] with p hp
  rw [measured hp s]
end AdS4CFT3.MellinOddKKFirstRadialObservedBand
