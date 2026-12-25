import AdS4CFT3.MellinOddKKTwist27SpectrumResumed
import AdS4CFT3.MellinOddKKTwist27Measure
/-!
# Absolute independent τ=27 cut with exact archived-source reattachment

The six new charge triangles are attached to the genuine original
physical spectrum by the separately checked resumed spectrum theorem.
For charges above p=13 the exact previous sixth-band physical table
is consumed at its original bounded scope. The candidate measure
module computes all thirteen absolute signed tree strengths and the
independent alternating original loop. This glue does not assume
the equality of those quantities or identify a continuous angular
distribution from a scalar sum.
-/
namespace AdS4CFT3.MellinOddKKTwist27ScalarCutResumed
open Finset
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFiniteTwistCutFrame (tree loop charge)
open MellinOddKKTwist27SpectrumResumed (Earlier SavedRows NewRows)
open MellinOddKKTwist27Measure (scalar readout mass share loopValue)
open MellinOddKKFastClosedTower (evaluate)
noncomputable section

/-- Precise restriction of the archived physical sixth triangle. -/
abbrev Higher := ∀ b:ℕ, 6≤b → b≤12 → ∀ q l, q+l≤6 →
    spectrum (oddCharge b) q l=MellinOddKKSixthTriangle.table (oddCharge b) q l

theorem source (old:Earlier) (saved:SavedRows) (new:NewRows) (high:Higher)
    {b:ℕ} (B:b≤12):
    spectrum (oddCharge b) (12-b) 0=scalar b (12-b):=by
  unfold scalar readout
  by_cases E0:b=0
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist27SpectrumResumed.physical3 old saved new _ _ (by decide)
  by_cases E1:b=1
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist27SpectrumResumed.physical5 old saved new _ _ (by decide)
  by_cases E2:b=2
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist27SpectrumResumed.physical7 old saved _ _ (by decide)
  by_cases E3:b=3
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist27SpectrumResumed.physical9 old saved _ _ (by decide)
  by_cases E4:b=4
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist27SpectrumResumed.physical11 old saved _ _ (by decide)
  by_cases E5:b=5
  · subst b
    simp only [oddCharge] <;> norm_num
    exact MellinOddKKTwist27SpectrumResumed.physical13 old saved _ _ (by decide)
  rw [ite_eq_right E0,ite_eq_right E1,ite_eq_right E2,ite_eq_right E3,
    ite_eq_right E4,ite_eq_right E5]
  exact high b (by omega) B _ _ (by omega)

theorem actual_mass (old:Earlier) (saved:SavedRows) (new:NewRows) (high:Higher)
    {b:ℕ} (B:b≤12):
    tree (fun c q=>spectrum (oddCharge c) q 0) 12 b=mass b:=by
  rw [←MellinOddKKTwist27Measure.entries ⟨b,by omega⟩]
  unfold tree
  dsimp only
  rw [source old saved new high B]

theorem cut (old:Earlier) (saved:SavedRows) (new:NewRows) (high:Higher):
    (∑b∈range 13,tree (fun c q=>spectrum (oddCharge c) q 0) 12 b)=loop 12:=by
  rw [MellinOddKKTwist27Measure.loop_exact,←MellinOddKKTwist27Measure.total]
  apply sum_congr rfl
  intro b hb
  exact actual_mass old saved new high (by have:=mem_range.mp hb;omega)

theorem detectors (old:Earlier) (saved:SavedRows) (new:NewRows) (high:Higher)
    (F:ℚ→ℚ):
    (∑b∈range 13,tree (fun c q=>spectrum (oddCharge c) q 0) 12 b*F (charge 12 b))=
      loop 12*∑b∈range 13,share b*F (charge 12 b):=by
  rw [MellinOddKKTwist27Measure.loop_exact,←MellinOddKKTwist27Measure.mass_total]
  apply sum_congr rfl
  intro b hb
  rw [actual_mass old saved new high (by have:=mem_range.mp hb;omega)]

/-- The exact original terminating evaluator, not an extra candidate
spectrum, also gives the same absolute independent optical sum. -/
theorem computed_cut (old:Earlier) (saved:SavedRows) (new:NewRows) (high:Higher):
    (∑b∈range 13,tree (fun c q=>evaluate (2*c+3) q 0) 12 b)=loop 12:=by
  rw [←cut old saved new high]
  apply sum_congr rfl
  intro b hb
  unfold tree
  dsimp only
  have E:evaluate (2*b+3) (12-b) 0=spectrum (oddCharge b) (12-b) 0:=by
    rw [MellinOddKKFastClosedTower.actual (2*b+3)
      (by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) b])]
    congr 2
    unfold oddCharge
    push_cast
    ring
  rw [E]

#print axioms source
#print axioms actual_mass
#print axioms cut
#print axioms detectors
#print axioms computed_cut
end
end AdS4CFT3.MellinOddKKTwist27ScalarCutResumed
