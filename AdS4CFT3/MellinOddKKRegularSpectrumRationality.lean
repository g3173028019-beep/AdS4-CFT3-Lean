import AdS4CFT3.MellinOddKKRegularTransferRationality
import AdS4CFT3.MellinOddKKRegularSpinRationalSpectrum
/-!
# The actual regular CFT tree coefficient has a pole-free rational certificate

The genuine bare source and original angular weight shifts are
rational with nonvanishing denominators on J≥0. Every actual
lower physical primary and Ward wave in the regular triangular
recursion stays on its certified regular domain. Therefore the
entire independently computed CFT spectrum ratio admits an
actual polynomial numerator and nonzero denominator on J≥2q.
-/
namespace AdS4CFT3.MellinOddKKRegularSpectrumRationality
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKChargeReadout (a₀ B₀)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ ward)
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKRegularRationalDomain
open MellinOddKKRegularSpinRationalSpectrum (pole raw coefficient head gain)
noncomputable section

theorem shiftA_rat {A:ℚ} (hA:0<A):RatOn 0 (shiftA A):=by
  unfold shiftA
  apply div (mul (add (const 0 A) (var 0)) (const 0 (A+1/2)))
    (mul (const 0 A) (add (add (const 0 A) (var 0)) (const 0 (1/2))))
  intro J H
  change A*(A+J+1/2)≠0
  positivity

theorem shiftJ_rat {A:ℚ} (hA:0<A):RatOn 0 (shiftJ A):=by
  unfold shiftJ
  have V:=add (const 0 A) (var 0)
  apply div (mul V (add V (const 0 1)))
    (mul (mul (const 0 16) (add V (const 0 (1/2)))) (add V (const 0 (3/2))))
  intro J H
  change 16*(A+J+1/2)*(A+J+3/2)≠0
  positivity

theorem radial_rat {A:ℚ} (hA:0<A) (q:ℕ):RatOn 0 (fun J=>radialProduct A J q):=by
  unfold radialProduct
  apply prod
  intro i _
  exact shiftA_rat (by positivity:0<A+i)

theorem spin_rat {A:ℚ} (hA:0<A) (k:ℕ):RatOn 0 (fun J=>spinProduct A J k):=by
  unfold spinProduct
  apply prod
  intro i _
  exact shift (shiftJ_rat hA) (2*i) 0 (by positivity)

theorem pole_rat {x:ℚ} (t:ℕ) (T:(t:ℚ)<x):RatOn 0 (fun J=>pole x J t):=by
  unfold pole
  have V:=add (const 0 x) (var 0)
  apply div (const 0 (poch (x-t) t*poch x t))
    (mul (mul (const 0 x) (rising (sub V (const 0 t)) t))
      (rising (add V (const 0 1)) t))
  intro J H
  have X:0<x:=by linarith [Nat.cast_nonneg (α:=ℚ) t]
  have P:0<x+J-t:=by linarith
  exact mul_ne_zero (mul_ne_zero X.ne' (positive P _).ne')
    (positive (by positivity:0<x+J+1) t).ne'

theorem raw_rat {p:ℚ} (hp:1<p) (q:ℕ):RatOn 0 (raw p q):=by
  have A:0<a₀ p:=by unfold a₀;linarith
  have B:0<B₀ p:=by unfold B₀;linarith
  unfold raw
  apply mul (radial_rat A q)
  apply sum
  intro k hk
  have R:k≤q:=by have:=mem_range.mp hk;omega
  have T:((q-k:ℕ):ℚ)<B₀ p+q:=by rw [Nat.cast_sub R];linarith [Nat.cast_nonneg (α:=ℚ) k]
  exact mul (const 0 (MellinOddKKAllBarePolePositiveFormula.short p q k)) (pole_rat (q-k) T)

theorem coefficient_rat {p:ℚ} (hp:1<p) (q:ℕ):
    RatOn (2*(q:ℚ)) (coefficient p q):=by
  have A:0<a₀ p:=by unfold a₀;linarith
  induction q using Nat.strong_induction_on with
  | ind q IH=>
    apply congr ?_ (fun J _=>by rw [coefficient])
    apply sub (restrict (raw_rat hp q) (by positivity))
    apply sum
    intro i _
    apply sum
    intro k hk
    have I:(i.val:ℚ)≤q:=by exact_mod_cast i.isLt.le
    have K:k≤q-i.val:=by have:=mem_range.mp hk;omega
    have Q:((q-i.val:ℕ):ℚ)=q-i.val:=Nat.cast_sub i.isLt.le
    have S:2*(i.val:ℚ)≤2*(q:ℚ)+2*k:=by linarith [Nat.cast_nonneg (α:=ℚ) k]
    have T:2*((q-i.val:ℕ):ℚ)≤2*(q:ℚ)+2*k:=by rw [Q];linarith [Nat.cast_nonneg (α:=ℚ) i.val,Nat.cast_nonneg (α:=ℚ) k]
    exact mul (mul (restrict (spin_rat A k) (by positivity))
      (shift (IH i.val i.isLt) (2*k) (2*q) S))
      (shift (MellinOddKKRegularTransferRationality.wave_rat (A:=a₀ p+i.val)
        (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i.val]) (q-i.val) k K) (2*k) (2*q) T)

theorem ward_rat {p:ℚ} (hp:1<p):RatOn 0 (ward p):=by
  unfold ward
  have V:=add (const 0 p) (mul (const 0 2) (var 0))
  apply div (mul (mul (const 0 (128*(p+1)*(p-1))) V) (add V (const 0 2)))
    (mul (mul (const 0 (3*(p+2)*p)) (add V (const 0 1))) (add V (const 0 3)))
  intro J H
  have P:0<p:=by linarith
  change 3*(p+2)*p*(p+2*J+1)*(p+2*J+3)≠0
  positivity

theorem ward_pos {p J:ℚ} (hp:1<p) (H:0≤J):0<ward p J:=by
  unfold ward
  have P:0<p:=by linarith
  exact div_pos (by positivity [sub_pos.mpr hp]) (by positivity)

theorem head_rat {p:ℚ} (hp:1<p) (q:ℕ):RatOn 0 (fun J=>head p J q):=by
  unfold head
  apply div (ward_rat (by linarith [Nat.cast_nonneg (α:=ℚ) q]:1<p+2*q))
    (mul (const 0 (16^q)) (ward_rat hp))
  intro J H
  exact mul_ne_zero (by positivity) (ward_pos hp H).ne'

theorem head_pos {p J:ℚ} (hp:1<p) (H:0≤J) (q:ℕ):0<head p J q:=by
  unfold head
  exact div_pos (ward_pos (by linarith [Nat.cast_nonneg (α:=ℚ) q]) H)
    (mul_pos (by positivity) (ward_pos hp H))

theorem gain_rat {p:ℚ} (hp:1<p) (q:ℕ):RatOn (2*(q:ℚ)) (fun J=>gain p J q):=by
  unfold gain
  apply div (coefficient_rat hp q) (restrict (head_rat hp q) (by positivity))
  intro J H
  have J0:0≤J:=le_trans (by positivity) H
  exact (head_pos hp J0 q).ne'

#print axioms gain_rat
end
end AdS4CFT3.MellinOddKKRegularSpectrumRationality
