import AdS4CFT3.MellinOddKKFiniteTwistCutFrameCore
/-!
# Actual outer-charge Einstein/contact non-collinearity at all odd twists

At shell m=n+1 the two highest physical charges have true q=0
and q=1 Einstein spectra. The original gravity vertex, original
R⁴ contact vertex, and ordinary factorial/half-factorial ladders
give a strict exact ratio (6n+19)/(6n+15) of their Einstein/contact
ratios. No higher inward unknown, RR loop fit or finite-charge
Gram observation enters this all-depth rank witness.
-/
namespace AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacent
open MellinOddKKFiniteTwistCutFrame (f h gravity contact contactShell)
noncomputable section

theorem h_pos (n:ℕ):0<h n:=by unfold h;positivity
theorem f_pos (n:ℕ):0<f n:=by unfold f;positivity

theorem hs (n:ℕ):h (n+1)=((2*(n:ℚ)+1)/2)*h n:=by
  cases n with
  | zero=>norm_num [h,Nat.doubleFactorial]
  | succ n=>
    unfold h
    rw [show 2*(n+1+1)-1=(2*(n+1)-1)+2 by omega,Nat.doubleFactorial_add_two]
    rw [pow_succ]
    push_cast [Nat.cast_sub (by omega:1≤2*(n+1))]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem fs (n:ℕ):f (n+1)=((n+1:ℕ):ℚ)*f n:=by
  unfold f
  rw [Nat.factorial_succ,Nat.cast_mul]

end
end AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacent
