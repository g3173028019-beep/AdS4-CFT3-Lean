import AdS4CFT3.MellinOddKKRegularSpectrumRationality
import AdS4CFT3.MellinOddRRAllOddRegularSpinRationalCriterion
import AdS4CFT3.MellinOddRRAllOddTreeCutPositive
/-!
# Independent relative tree-square cut is pole-free rational in regular spin

The six original generalized-free Gram ladders are individually
positive. Gravity normalization is fixed and the independent
actual CFT primary gain of each physical charge is rational on
its own regular inward ray. All those rays contain J≥2r.
The true seven-or-higher-charge tree cut has a polynomial
fraction with nonvanishing denominator throughout that ray.
-/
namespace AdS4CFT3.MellinOddRRAllOddRegularTreeRationality
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKRegularRationalDomain
open MellinOddKKFiniteTwistCutFrame (gravity free)
open MellinOddRRAllOddRegularSpinRationalCriterion (ladder normRatio leadRatio vertexRatio relativeTree)
noncomputable section

theorem ladder_rat {a:ℚ} (ha:0<a) (d:ℕ):RatOn 0 (fun J=>ladder a J d):=by
  unfold ladder
  apply div (rising (add (const 0 a) (var 0)) d) (const 0 (poch a d))
  intro J H
  exact (positive ha _).ne'

theorem ladder_pos {a J:ℚ} (ha:0<a) (H:0≤J) (d:ℕ):0<ladder a J d:=by
  unfold ladder
  exact div_pos (positive (by positivity) _) (positive ha _)

theorem free_pos (r b:ℕ) (B:b≤r):0<free r b:=by
  rw [←MellinOddKKSpinningFreeNorm.scalar r b]
  exact MellinOddRRAllOddTreeCutPositive.norm_pos r b B 0

theorem norm_rat (r b:ℕ):RatOn 0 (normRatio r b):=by
  unfold normRatio
  have L (a:ℚ) (H:0<a) (d:ℕ):RatOn 0 (fun J=>ladder a J d):=ladder_rat H d
  apply mul (const 0 (free r b/(8/7)))
  apply div (mul (mul (L (3/2) (by norm_num) r) (L 6 (by norm_num) (2*r)))
      (L (11/2) (by norm_num) (r+b)))
    (mul (mul (L (11/2) (by norm_num) (2*r)) (L 5 (by norm_num) r))
      (L (3/2) (by norm_num) (r-b)))
  intro J H
  exact mul_ne_zero (mul_ne_zero (ladder_pos (by norm_num:0<(11/2:ℚ)) H (2*r)).ne' (ladder_pos (by norm_num:0<(5:ℚ)) H r).ne')
    (ladder_pos (by norm_num:0<(3/2:ℚ)) H (r-b)).ne'

theorem norm_pos (r b:ℕ) (B:b≤r) {J:ℚ} (H:0≤J):0<normRatio r b J:=by
  unfold normRatio
  have L (a:ℚ) (h:0<a) (d:ℕ):0<ladder a J d:=ladder_pos h H d
  exact mul_pos (div_pos (free_pos r b B) (by norm_num))
    (div_pos (mul_pos (mul_pos (L (3/2) (by norm_num) r) (L 6 (by norm_num) (2*r)))
      (L (11/2) (by norm_num) (r+b)))
      (mul_pos (mul_pos (L (11/2) (by norm_num) (2*r)) (L 5 (by norm_num) r))
        (L (3/2) (by norm_num) (r-b))))

theorem lead_rat (b:ℕ):RatOn 0 (leadRatio b):=by
  unfold leadRatio
  apply div (ladder_rat (by norm_num:0<(3/2:ℚ)) b) (ladder_rat (by norm_num:0<(2:ℚ)) b)
  intro J H
  exact (ladder_pos (by norm_num:0<(2:ℚ)) H b).ne'

theorem vertex_rat (r b:ℕ):RatOn (2*(r:ℚ)) (vertexRatio r b):=by
  unfold vertexRatio
  have P:1<2*(b:ℚ)+3:=by linarith [Nat.cast_nonneg (α:=ℚ) b]
  have H:2*((r-b:ℕ):ℚ)≤2*(r:ℚ):=by
    have T:((r-b:ℕ):ℚ)≤r:=by exact_mod_cast Nat.sub_le r b
    linarith
  exact mul (mul (const (2*(r:ℚ)) (gravity b/gravity 0))
    (restrict (lead_rat b) (by positivity)))
    (restrict (MellinOddKKRegularSpectrumRationality.gain_rat P (r-b)) H)

theorem tree_rat (r:ℕ):RatOn (2*(r:ℚ)) (relativeTree r):=by
  unfold relativeTree
  apply sum
  intro b hb
  have B:b≤r:=by have:=mem_range.mp hb;omega
  apply div (pow (vertex_rat r b) 2) (restrict (norm_rat r b) (by positivity))
  intro J H
  have P:0≤J:=le_trans (by positivity) H
  exact (norm_pos r b B P).ne'

#print axioms tree_rat
end
end AdS4CFT3.MellinOddRRAllOddRegularTreeRationality
