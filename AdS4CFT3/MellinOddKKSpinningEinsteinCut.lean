import AdS4CFT3.MellinOddKKFiniteTwistSpinWedge
import AdS4CFT3.MellinOddKKSpinningFreeNorm
/-!
# Odd Einstein–Einstein two-particle cut including spin

We use the physical odd GFFT normalizations at the actual Mellin
spin, not the former scalar denominator. ACR 2207.11138v3 (2.23)
unmixes the two Einstein insertions, with the odd square-root branch
contributing two in (2.27). The result covers every populated charge
in the 36 spin/twist pairs m+J/2≤7. Its input is the true finite
Ward expansion and the stated free norm, not one-loop fitting data.
This is a tree prediction of the pure-gravity absorptive projection;
it does not compare to a separately integrated all-spin one-loop pole.
-/
namespace AdS4CFT3.MellinOddKKSpinningEinsteinCut
open Finset
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKFiniteTwistSpinWedge (resolved momentum)
open MellinOddKKSpinningFreeNorm (spin)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSixthFiniteSource (Archive)
def row (m l b:ℕ):ℚ:=2*(gravity b*resolved m l b)^2/spin m b (2*l)
def pure (m l:ℕ):ℚ:=∑b∈range (m+1),row m l b
def normPositive (m b:ℕ):Prop:=0<MellinOddKKFiniteTwistCutFrame.free m b
theorem free_positive (m b:ℕ):normPositive m b:=by
  have H (k:ℕ):0<MellinOddKKFiniteTwistCutFrame.h k:=by unfold MellinOddKKFiniteTwistCutFrame.h;positivity
  have F (k:ℕ):0<MellinOddKKFiniteTwistCutFrame.f k:=by unfold MellinOddKKFiniteTwistCutFrame.f;positivity
  unfold normPositive MellinOddKKFiniteTwistCutFrame.free MellinOddKKFiniteTwistCutFrame.normShell
  apply mul_pos
  · apply mul_pos
    · exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (F _)) (H _)) (F _))
        (mul_pos (mul_pos (H _) (H _)) (F _))
    · exact div_pos (by positivity) (mul_pos (F _) (F _))
  · exact div_pos (mul_pos (F _) (H _)) (mul_pos (F _) (H _))
theorem metric {m b:ℕ} (c:b≤m) (J:ℕ):0<spin m b J:=
  mul_pos (free_positive _ _) (MellinOddKKSpinningFreeNorm.factor_pos c _)
theorem row_nonnegative {m b:ℕ} (c:b≤m) (l:ℕ):0≤row m l b:=
  div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (metric c _).le
theorem pure_positive:∀m:Fin 8,∀l:Fin (8-m.val),0<pure m l:=by decide +kernel
noncomputable section
def observation (m l:ℕ) (A:ℕ→ℕ→ℕ→ℝ) (F:ℝ→ℝ):ℝ:=
  ∑b∈range (m+1),2*(A b (m-b) l)^2/(spin m b (2*l):ℝ)*F (momentum m b:ℝ)
theorem physical {m l:ℕ} (depth:m+l≤7) (old:∀b,b≤m→Archive (oddCharge b))
    {A:ℕ→ℕ→ℕ→ℝ} (W:MellinOddKKFiniteTwistWardUnits.Inputs 7 A) (F:ℝ→ℝ):
    observation m l A F=∑b∈range (m+1),(row m l b:ℝ)*F (momentum m b:ℝ):=by
  unfold observation;apply sum_congr rfl;intro b hb
  have B:b≤m:=by have:=mem_range.mp hb;omega
  rw [MellinOddKKFiniteTwistSpinWedge.physical depth B (old b B) W]
  unfold row;push_cast <;> rfl
theorem closure {m l:ℕ} (depth:m+l≤7) (old:∀b,b≤m→Archive (oddCharge b))
    {A:ℕ→ℕ→ℕ→ℝ} (W:MellinOddKKFiniteTwistWardUnits.Inputs 7 A):
    observation m l A (fun _=>1)=(pure m l:ℝ):=by
  rw [physical depth old W];simp only [pure,Rat.cast_sum,mul_one]
/-- If the free Gram metric is supplied in the original spinning-Gamma
convention rather than as a rational row, only the archived scalar
calibration is needed at each charge. -/
theorem gamma_observation {m l:ℕ} (depth:m+l≤7) (old:∀b,b≤m→Archive (oddCharge b))
    {A:ℕ→ℕ→ℕ→ℝ} (W:MellinOddKKFiniteTwistWardUnits.Inputs 7 A)
    {C:ℕ→ℝ} (raw:∀b,b≤m→C b*MellinOddKKSpinningFreeNorm.observed m b 0=
      (MellinOddKKFiniteTwistCutFrame.free m b:ℝ)) (F:ℝ→ℝ):
    (∑b∈range (m+1),2*(A b (m-b) l)^2/(C b*MellinOddKKSpinningFreeNorm.observed m b (2*l))*F (momentum m b:ℝ))=
    ∑b∈range (m+1),(row m l b:ℝ)*F (momentum m b:ℝ):=by
  rw [←physical depth old W];unfold observation
  apply sum_congr rfl;intro b hb
  have B:b≤m:=by have:=mem_range.mp hb;omega
  rw [MellinOddKKSpinningFreeNorm.normalized B (raw b B)]
#print axioms gamma_observation
end
end AdS4CFT3.MellinOddKKSpinningEinsteinCut
