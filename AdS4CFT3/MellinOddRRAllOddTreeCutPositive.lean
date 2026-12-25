import AdS4CFT3.MellinOddRRAllOddTreeCut
/-!
# Strict positivity of the actual Einstein-square cut at all odd shells

The original charge-resolved independent physical tree cut has
positive spinning Gram norms and nonnegative squared insertions.
The outermost charge b=r has a genuinely nonzero leading tree
coefficient at every even spin, so the total cut is strictly
positive for every r,l, not only the old finite spin/twist wedge.
This is a constraint on the separately computed RR source, not
a proof of the all-depth optical identity.
-/
namespace AdS4CFT3.MellinOddRRAllOddTreeCutPositive
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFiniteTwistCutFrame (free gravity)
open MellinOddKKSpinningFreeNorm (spin factor_pos)
open MellinOddKKAbsoluteLeadingFormula (closed)
open MellinOddKKChargeReadout (spectrum)
open MellinOddRRAllOddTreeCut (prediction vertex)
noncomputable section

theorem norm_pos (r b:ℕ) (B:b≤r) (J:ℕ):0<spin r b J:=by
  have P:0<free r b:=by
    have H (k:ℕ):0<MellinOddKKFiniteTwistCutFrame.h k:=by
      unfold MellinOddKKFiniteTwistCutFrame.h
      positivity
    have F (k:ℕ):0<MellinOddKKFiniteTwistCutFrame.f k:=by
      unfold MellinOddKKFiniteTwistCutFrame.f
      positivity
    unfold free MellinOddKKFiniteTwistCutFrame.normShell
    apply mul_pos
    · apply mul_pos
      · exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (F _)) (H _)) (F _))
          (mul_pos (mul_pos (H _) (H _)) (F _))
      · exact div_pos (by positivity) (mul_pos (F _) (F _))
    · exact div_pos (mul_pos (F _) (H _)) (mul_pos (F _) (H _))
  unfold spin
  exact mul_pos P (factor_pos B J)

theorem gravity_ne (b:ℕ):gravity b≠0:=by
  unfold gravity MellinOddKKFiniteTwistCutFrame.h MellinOddKKFiniteTwistCutFrame.f
  positivity

theorem leading_pos {p:ℚ} (H:1<p) (J:ℕ):0<closed p J:=by
  unfold closed
  have P:0<p/2:=by linarith
  have Q:0<(p+1)/2:=by linarith
  exact div_pos (mul_pos (by positivity) (positive P J))
    (mul_pos (positive (by norm_num:0<(1/2:ℚ)) _) (positive Q _))

theorem outer_pos (r l:ℕ):0<spectrum (2*(r:ℚ)+3) 0 l:=by
  have P:1<((2*r+3:ℕ):ℚ):=by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) r]
  have H:=MellinOddKKAbsoluteLeadingFormula.actual (2*r+3) l P
  push_cast at H
  rw [H]
  exact leading_pos (by linarith [Nat.cast_nonneg (α:=ℚ) r]) _

theorem channel_nonneg {r b:ℕ} (H:b≤r) (l:ℕ):0≤(vertex r b l)^2/spin r b (2*l):=
  div_nonneg (sq_nonneg _) (norm_pos r b H _).le

theorem outer_strict (r l:ℕ):0<(vertex r r l)^2/spin r r (2*l):=by
  unfold vertex
  rw [Nat.sub_self]
  exact div_pos (sq_pos_of_ne_zero (mul_ne_zero (gravity_ne r) (outer_pos r l).ne'))
    (norm_pos r r (by omega) _)

theorem strict (r l:ℕ):0<prediction r l:=by
  unfold prediction
  rw [sum_range_succ]
  have P:0≤∑b∈range r,(vertex r b l)^2/spin r b (2*l):=by
    apply sum_nonneg
    intro b hb
    exact channel_nonneg (by have:=mem_range.mp hb;omega) l
  exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos P (outer_strict r l))

#print axioms strict
end
end AdS4CFT3.MellinOddRRAllOddTreeCutPositive
