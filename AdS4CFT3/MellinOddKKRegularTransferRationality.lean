import AdS4CFT3.MellinOddKKRegularMarkRationality
import AdS4CFT3.MellinOddKKRegularSpinRationalTransfer
/-!
# Actual regular physical Ward wave is pole-free rational in spin

All outer normalizing, radial and falling factors have strictly
nonzero denominators at J≥2d. Each actual constituent angular
row is evaluated at the shifted spin J−2r which remains in
its own regular ray J−2r≥2(d−r). Thus the entire true regular
physical descendant wave has a polynomial numerator and
nonvanishing polynomial denominator on its full physical ray.
-/
namespace AdS4CFT3.MellinOddKKRegularTransferRationality
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKRegularRationalDomain
open MellinOddKKRegularMarkRationality (row_rat)
open MellinOddKKRegularSpinRationalTransfer (envelope radial scale wave)
noncomputable section

theorem envelope_rat {A:ℚ} (hA:1/2<A) (d:ℕ):
    RatOn (2*(d:ℚ)) (fun J=>envelope A J d):=by
  let B:ℚ:=2*(d:ℚ)
  have V:=sub (add (const B A) (var B)) (const B d)
  have W:=sub (add (const B (2*A)) (var B)) (const B (1/2))
  unfold envelope
  apply div (mul (const B (4^d*poch A d^2)) (rising (add V (const B (1/2))) d))
    (mul (mul (const B d.factorial) (rising W d)) (rising V d))
  intro J H
  have P:0<A+J-d:=by unfold B at H;linarith [Nat.cast_nonneg (α:=ℚ) d]
  have Q:0<2*A+J-1/2:=by unfold B at H;linarith [Nat.cast_nonneg (α:=ℚ) d]
  exact mul_ne_zero (mul_ne_zero (by positivity) (positive Q _).ne') (positive P _).ne'

theorem radial_rat (A:ℚ) (d r:ℕ) (R:r≤d):
    RatOn (2*(d:ℚ)) (fun J=>radial A J d r):=by
  let B:ℚ:=2*(d:ℚ)
  have V:=sub (sub (const B (3/2-2*A)) (var B)) (const B d)
  have W:=sub (add (const B (1/2)) (var B)) (const B r)
  unfold radial
  apply div (mul (mul (const B ((-1:ℚ)^r)) (rising V r)) (const B (poch (-(d:ℚ)) r)))
    (mul (rising W r) (const B r.factorial))
  intro J H
  have R':(r:ℚ)≤d:=by exact_mod_cast R
  have P:0<1/2+J-r:=by unfold B at H;linarith [Nat.cast_nonneg (α:=ℚ) d]
  exact mul_ne_zero (positive P _).ne' (by positivity)

theorem scale_rat (B:ℚ) {A:ℚ} (hA:1/2<A) (r:ℕ):
    RatOn B (fun J=>scale A J r):=by
  unfold scale
  apply div (mul (falling (var B) (2*r)) (const B (poch (A-1/2) r)))
    (const B (4^r*poch A r^3))
  intro J H
  exact mul_ne_zero (by positivity) (pow_ne_zero _ (positive (by linarith:0<A) _).ne')

theorem wave_rat {A:ℚ} (hA:1/2<A) (d k:ℕ) (K:k≤d):
    RatOn (2*(d:ℚ)) (fun J=>wave A J d k):=by
  unfold wave
  apply mul (envelope_rat hA d)
  apply sum
  intro r hr
  have R:r≤d:=by have:=mem_range.mp hr;omega
  have Z:1/2<A+r:=by linarith [Nat.cast_nonneg (α:=ℚ) r]
  have E:2*((d-r:ℕ):ℚ)≤2*(d:ℚ)+(-2*(r:ℚ)):=by rw [Nat.cast_sub R];ring_nf;exact le_rfl
  have T:=shift (row_rat Z (d-r) (k-r)) (-2*(r:ℚ)) (2*(d:ℚ)) E
  have S:RatOn (2*(d:ℚ)) (fun J=>MellinOddKKRegularSpinRationalMarks.rowRational (A+r) (J-2*r) (d-r) (k-r)):=
    congr T (fun J _=>by rw [show J+(-2*(r:ℚ))=J-2*r by ring])
  exact mul (mul (radial_rat A d r R) (scale_rat _ hA r)) S

#print axioms wave_rat
end
end AdS4CFT3.MellinOddKKRegularTransferRationality
