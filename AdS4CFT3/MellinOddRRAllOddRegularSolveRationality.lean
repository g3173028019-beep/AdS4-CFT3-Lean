import AdS4CFT3.MellinOddKKRegularTransferRationality
import AdS4CFT3.MellinOddRRAllOddRegularSpinRationalSolve
/-!
# The independently projected regular RR primary has a pole-free polynomial pair

The true bare Mellin source has nonvanishing shifted rising
denominators on nonnegative spin. Its original first-shell
shape ratio is also pole-free. Under J≥2r the actual descendant
recursion only uses earlier regular primary and wave domains.
Thus the independently calculated bulk RR primary is an
actual rational function with a nonvanishing denominator
throughout the physical regular-spin ray.
-/
namespace AdS4CFT3.MellinOddRRAllOddRegularSolveRationality
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKRegularRationalDomain
open MellinOddRRAllOddRegularSpinRationalSolve (raw higher reciprocal coefficient)
open MellinOddRRAllOddFifthShellData (shapeProduct)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddAbsoluteNormalization (ddFactor)
open MellinOddRRAllOddHigherRawSpin (K mix)
noncomputable section

theorem reciprocal_rat (u k:ℕ):RatOn 0 (reciprocal u k):=by
  unfold reciprocal
  apply div (const 0 ((2*u+8-k).factorial:ℚ))
    (mul (const 0 (k.factorial:ℚ)) (rising (add (add (var 0) (const 0 k)) (const 0 1)) (2*u+8-k+1-k)))
  intro J H
  change ((k.factorial:ℕ):ℚ)*poch (J+k+1) (2*u+8-k+1-k)≠0
  exact mul_ne_zero (by positivity) (positive (by positivity) _).ne'

theorem shift_rat (r:ℕ):
    RatOn 0 (MellinOddRRAllOddRegularSpinRationalSolve.shift r):=by
  unfold MellinOddRRAllOddRegularSpinRationalSolve.shift
  apply mul
  · apply pow (div (rising (add (const 0 (7/2)) (var 0)) r) (const 0 (poch (7/2) r)) _)
    intro J H
    exact (positive (by norm_num) _).ne'
  · apply div (const 0 (poch 6 (2*r))) (rising (add (const 0 6) (mul (const 0 2) (var 0))) (2*r))
    intro J H
    change poch (6+2*J) (2*r)≠0
    exact (positive (by positivity) _).ne'

theorem higher_rat (u:ℕ):RatOn 0 (higher u):=by
  unfold higher MellinOddRRAllOddRegularSpinRationalSolve.sum
  apply mul
  · exact mul (mul (mul (mul (const 0 (2*ddFactor (u+2)*K u/7560))
      (add (var 0) (const 0 1))) (add (var 0) (const 0 3))) (add (var 0) (const 0 5))) (shift_rat _)
  · apply sum
    intro i _
    apply sum
    intro l _
    exact mul (const 0 (mix u i l)) (reciprocal_rat u (i+l))

theorem low1_rat:RatOn 0 MellinOddRRAllOddLowSpinExact.ratio:=by
  unfold MellinOddRRAllOddLowSpinExact.ratio MellinOddRRAllOddLowProjectorRatios.polynomial
  let X:=var 0
  have P:=add (add (add (add (mul (const 0 8) (pow X 4)) (mul (const 0 128) (pow X 3)))
    (mul (const 0 979) (pow X 2))) (mul (const 0 3736) X)) (const 0 5202)
  apply div (mul (mul (const 0 5) (add (mul (const 0 2) X) (const 0 7))) P)
    (mul (mul (mul (mul (mul (const 0 56) (add X (const 0 2))) (add X (const 0 3)))
      (add X (const 0 4))) (add X (const 0 6))) (add X (const 0 7)))
  intro J H
  change 56*(J+2)*(J+3)*(J+4)*(J+6)*(J+7)≠0
  positivity

theorem raw_rat (r:ℕ):RatOn 0 (raw r):=by
  cases r with
  | zero=>exact const 0 1
  | succ r=>cases r with
    | zero=>exact low1_rat
    | succ u=>exact higher_rat u

theorem shapeShift_rat:RatOn 0 shapeShift:=by
  unfold shapeShift
  let X:=var 0
  let V:=mul (const 0 2) X
  apply div (mul (mul (add X (const 0 1)) (add V (const 0 7))) (add V (const 0 9)))
    (mul (mul (mul (const 0 64) (add X (const 0 3))) (add X (const 0 4))) (add X (const 0 7)))
  intro J H
  change 64*(J+3)*(J+4)*(J+7)≠0
  positivity

theorem shape_rat (k:ℕ):RatOn 0 (fun J=>shapeProduct J k):=by
  unfold shapeProduct
  apply prod
  intro i _
  exact shift shapeShift_rat (2*i) 0 (by positivity)

theorem coefficient_rat (r:ℕ):RatOn (2*(r:ℚ)) (coefficient r):=by
  induction r using Nat.strong_induction_on with
  | ind r IH=>
    apply congr ?_ (fun J _=>by rw [coefficient])
    apply sub (restrict (raw_rat r) (by positivity))
    apply sum
    intro i _
    apply sum
    intro k hk
    have I:(i.val:ℚ)≤r:=by exact_mod_cast i.isLt.le
    have K:k≤r-i.val:=by have:=mem_range.mp hk;omega
    have Q:((r-i.val:ℕ):ℚ)=r-i.val:=Nat.cast_sub i.isLt.le
    have S:2*(i.val:ℚ)≤2*(r:ℚ)+2*k:=by linarith [Nat.cast_nonneg (α:=ℚ) k]
    have T:2*((r-i.val:ℕ):ℚ)≤2*(r:ℚ)+2*k:=by rw [Q];linarith [Nat.cast_nonneg (α:=ℚ) i.val,Nat.cast_nonneg (α:=ℚ) k]
    exact mul (mul (restrict (shape_rat k) (by positivity))
      (shift (IH i.val i.isLt) (2*k) (2*r) S))
      (shift (MellinOddKKRegularTransferRationality.wave_rat (A:=MellinOddKKChargeReadout.a₀ 3+i.val)
        (by unfold MellinOddKKChargeReadout.a₀;linarith [Nat.cast_nonneg (α:=ℚ) i.val]) (r-i.val) k K) (2*k) (2*r) T)

#print axioms coefficient_rat
end
end AdS4CFT3.MellinOddRRAllOddRegularSolveRationality
