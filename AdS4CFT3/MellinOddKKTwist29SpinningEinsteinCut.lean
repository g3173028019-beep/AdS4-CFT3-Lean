import AdS4CFT3.MellinOddKKTwist29SpinWedge
import AdS4CFT3.MellinOddKKSpinningFreeNorm
/-!
# High-spin pure Einstein absorptive tree prediction

All measured Einstein weights now use the independent original
spinning GFFT metric, rather than the spin-zero scalar value. ACR
2207.11138v3 (2.23),(2.27): the odd square-root branch contributes
two to the pure Einstein×Einstein cut. The present theorem recovers a
detector-weighted finite CFT spectral prediction. It is not an
independently integrated pure-gravity bulk loop comparison, nor a
claim about the full continuum angular distribution.
-/
namespace AdS4CFT3.MellinOddKKTwist29SpinningEinsteinCut
open Finset
open MellinOddKKFiniteTwistCutFrame (gravity free charge h f)
open MellinOddKKTwist29Measure (readout)
open MellinOddKKTwist27SpectrumResumed (Earlier SavedRows)
open MellinOddKKTwist27NewRowsResumed (SavedPieces)
open MellinOddKKTwist29Charge15Spectrum (Higher)
open MellinOddKKTwist29NormalizedP3ArchivedConversionBridge (SavedConversion)
open MellinOddKKFiniteTwistWardUnits (Inputs)
open MellinOddKKSpinningFreeNorm (spin factor_pos observed)
noncomputable section

def row (m l b:ℕ):ℚ:=
    2*(gravity b*readout b (m-b) l)^2/spin m b (2*l)

def pure (m l:ℕ):ℚ:=∑b∈range (m+1),row m l b

/-- The same published scalar norm and true six-factor spin ratio
give a strictly positive Gram denominator at every populated charge. -/
theorem metric {m b:ℕ} (B:b≤m) (l:ℕ):0<spin m b (2*l):=by
  have H (k:ℕ):0<h k:=by unfold h;positivity
  have F (k:ℕ):0<f k:=by unfold f;positivity
  unfold spin
  apply mul_pos _ (factor_pos B _)
  unfold free MellinOddKKFiniteTwistCutFrame.normShell
  apply mul_pos
  · apply mul_pos
    · exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (F _)) (H _)) (F _))
        (mul_pos (mul_pos (H _) (H _)) (F _))
    · exact div_pos (by positivity) (mul_pos (F _) (F _))
  · exact div_pos (mul_pos (F _) (H _)) (mul_pos (F _) (H _))

theorem row_nonnegative {m b:ℕ} (B:b≤m) (l:ℕ):0≤row m l b:=
  div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (metric B l).le

theorem pure_nonnegative (m l:ℕ):0≤pure m l:=by
  unfold pure
  apply sum_nonneg
  intro b hb
  exact row_nonnegative (by have:=mem_range.mp hb;omega) l

def observation (m l:ℕ) (A:ℕ→ℕ→ℕ→ℝ) (F:ℕ→ℝ→ℝ):ℝ:=
  ∑b∈range (m+1),2*(A b (m-b) l)^2/(spin m b (2*l):ℝ)*F (2*l) (charge m b:ℝ)

theorem physical (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (C:SavedConversion) (high:Higher) {m l:ℕ}
    (depth:m+l≤13) {A:ℕ→ℕ→ℕ→ℝ} (W:Inputs 13 A) (F:ℕ→ℝ→ℝ):
    observation m l A F=∑b∈range (m+1),(row m l b:ℝ)*F (2*l) (charge m b:ℝ):=by
  unfold observation
  apply sum_congr rfl
  intro b hb
  have B:b≤m:=by have:=mem_range.mp hb;omega
  rw [MellinOddKKTwist29SpinWedge.physical old saved pieces C high depth B W]
  unfold row
  push_cast <;> rfl

theorem closure (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (C:SavedConversion) (high:Higher) {m l:ℕ}
    (depth:m+l≤13) {A:ℕ→ℕ→ℕ→ℝ} (W:Inputs 13 A):
    observation m l A (fun _ _=>1)=(pure m l:ℝ):=by
  rw [physical old saved pieces C high depth W]
  simp only [pure,Rat.cast_sum,mul_one]

/-- The identical observation may be specified in the original
spinning-Gamma convention. Only its established scalar calibration
is an input; the spin dependence is derived, not assumed. -/
theorem gamma_observation (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (C:SavedConversion) (high:Higher) {m l:ℕ}
    (depth:m+l≤13) {A:ℕ→ℕ→ℕ→ℝ} (W:Inputs 13 A)
    {G:ℕ→ℝ} (raw:∀b,b≤m→G b*observed m b 0=(free m b:ℝ)) (F:ℕ→ℝ→ℝ):
    (∑b∈range (m+1),2*(A b (m-b) l)^2/(G b*observed m b (2*l))*F (2*l) (charge m b:ℝ))=
    ∑b∈range (m+1),(row m l b:ℝ)*F (2*l) (charge m b:ℝ):=by
  rw [←physical old saved pieces C high depth W]
  unfold observation
  apply sum_congr rfl
  intro b hb
  have B:b≤m:=by have:=mem_range.mp hb;omega
  rw [MellinOddKKSpinningFreeNorm.normalized B (raw b B)]

#print axioms metric
#print axioms pure_nonnegative
#print axioms physical
#print axioms gamma_observation
end
end AdS4CFT3.MellinOddKKTwist29SpinningEinsteinCut
