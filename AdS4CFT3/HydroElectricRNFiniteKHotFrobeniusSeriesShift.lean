import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSeriesBounds
/-!
# Exact shift of convergent horizon power series
Zero-padded shifts retain the finite-power coefficients when
multiplying the true differentiated horizon sums by x.
All shifted sequences remain summable and have identical
tsum before multiplication by the explicit external x^j.
This is the bridge from the actual convergent sums to the
coefficientwise original radial differential residual.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def zeroShift (f:ℕ→ℂ):ℕ→ℂ
  | 0 => 0
  | n+1 => f n

def zeroShiftN : ℕ→(ℕ→ℂ)→ℕ→ℂ
  | 0 => id
  | n+1 => fun f=>zeroShift (zeroShiftN n f)

lemma zeroShift_summable {f:ℕ→ℂ} (S:Summable f):Summable (zeroShift f):=by
  apply (summable_nat_add_iff 1).mp
  exact S

lemma zeroShift_tsum {f:ℕ→ℂ} (S:Summable f):
    (∑'n:ℕ,zeroShift f n)=∑'n:ℕ,f n:=by
  rw [(zeroShift_summable S).tsum_eq_zero_add]
  simp only [zeroShift,zero_add]

lemma zeroShiftN_summable {f:ℕ→ℂ} (S:Summable f) (n:ℕ):Summable (zeroShiftN n f):=by
  induction n with
  |zero=>exact S
  |succ n ih=>exact zeroShift_summable ih

lemma zeroShiftN_tsum {f:ℕ→ℂ} (S:Summable f) (n:ℕ):
    (∑'k:ℕ,zeroShiftN n f k)=∑'k:ℕ,f k:=by
  induction n with
  |zero=>rfl
  |succ n ih=>
    change (∑'k:ℕ,zeroShift (zeroShiftN n f) k)=_
    rw [zeroShift_tsum (zeroShiftN_summable S n),ih]

lemma frobCoeff_first_equation (a K c:ℝ) (s H:ℂ) (D:frobDen a s 1≠0):
    frobDen a s 1*frobCoeff a K c s H 1=frobA a K c 1*frobCoeff a K c s H 0:=by
  change frobDen a s 1*((frobA a K c 1*H+frobB a c 1*0+frobC a 1*0)/frobDen a s 1)=_
  rw [mul_comm (frobDen a s 1),div_mul_cancel₀ _ D]
  simp [frobCoeff_zero]

lemma frobCoeff_second_equation (a K c:ℝ) (s H:ℂ) (D:frobDen a s 2≠0):
    frobDen a s 2*frobCoeff a K c s H 2=
      frobA a K c 2*frobCoeff a K c s H 1+frobB a c 2*frobCoeff a K c s H 0:=by
  change frobDen a s 2*((frobA a K c 2*frobCoeff a K c s H 1+
    frobB a c 2*H+frobC a 2*0)/frobDen a s 2)=_
  rw [mul_comm (frobDen a s 2),div_mul_cancel₀ _ D]
  simp [frobCoeff_zero]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
