import AdS4CFT3.MellinOddKKTwentyOneAssembledSources
import AdS4CFT3.MellinOddKKTwentyOneTenMassTable
/-!
# Lift τ=21 candidate mass arithmetic to the actual mixed absorptive cut

The three newly reached odd-charge scalar primaries are read from
their original full triangular Ward equation. All other charges are
within the previously verified sixth triangle. The independent ACR
quartic pole projection is not used in solving either tree source.
This imports the old finite mass check rather than repeating it.
-/
namespace AdS4CFT3.MellinOddKKTwentyOnePhysicalCutLift
open Finset
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKTwentyOneAssembledSources (Earlier)
open MellinOddKKTwentyOneTenMassTable (sample readout mass share finite_sum calibrated)
open MellinOddKKFiniteTwistCutFrame (tree loop charge gravity contact free)
noncomputable section

abbrev earlierHigher:=∀b:ℕ,3≤b→b≤9→∀q l,q+l≤6→
  spectrum (oddCharge b) q l=MellinOddKKSixthTriangle.table (oddCharge b) q l

def truth (b q:ℕ):ℚ:=spectrum (oddCharge b) q 0

theorem real_entry (h:Earlier) (H:earlierHigher) {b:ℕ} (B:b≤9):
    truth b (9-b)=sample b (9-b):=by
  by_cases a:b=0
  · subst b;unfold truth sample readout
    rw [show oddCharge 0=3 by norm_num [oddCharge],ite_eq_left rfl]
    exact MellinOddKKTwentyOneAssembledSources.spectrum3 h _ _ (by decide)
  by_cases a':b=1
  · subst b;unfold truth sample readout
    rw [show oddCharge 1=5 by norm_num [oddCharge],ite_eq_right (show (1:ℕ)≠0 by decide),ite_eq_left rfl]
    exact MellinOddKKTwentyOneAssembledSources.spectrum5 h _ _ (by decide)
  by_cases a'':b=2
  · subst b;unfold truth sample readout
    rw [show oddCharge 2=7 by norm_num [oddCharge],ite_eq_right (show (2:ℕ)≠0 by decide),
      ite_eq_right (show (2:ℕ)≠1 by decide),ite_eq_left rfl]
    exact MellinOddKKTwentyOneAssembledSources.spectrum7 h _ _ (by decide)
  unfold truth sample readout;rw [ite_eq_right a,ite_eq_right a',ite_eq_right a'']
  exact H b (by omega) B _ _ (by omega)

theorem local_mass (h:Earlier) (H:earlierHigher) {b:ℕ} (B:b≤9):
    tree truth 9 b=mass b:=by unfold mass tree;rw [real_entry h H B]

theorem cut (h:Earlier) (H:earlierHigher):
    ∑b∈range 10,tree truth 9 b=loop 9:=by
  rw [←finite_sum];apply sum_congr rfl;intro b hb
  exact local_mass h H (by have:=mem_range.mp hb;omega)

theorem detector (h:Earlier) (H:earlierHigher) (f:ℚ→ℚ):
    (∑b∈range 10,tree truth 9 b*f (charge 9 b))=
      loop 9*(∑b∈range 10,share b*f (charge 9 b)):=by
  rw [←calibrated f];apply sum_congr rfl;intro b hb
  rw [local_mass h H (by have:=mem_range.mp hb;omega)]

#print axioms cut
#print axioms detector
end
end AdS4CFT3.MellinOddKKTwentyOnePhysicalCutLift
