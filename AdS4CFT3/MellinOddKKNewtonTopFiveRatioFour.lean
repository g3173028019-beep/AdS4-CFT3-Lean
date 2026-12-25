import AdS4CFT3.MellinOddKKNewtonTopFiveRatioThree
/-!
# Exact fourth deficit ratio of the original depth tower

This is the remaining outer marker required to reach four
units above the lowest even spin at arbitrary depth. The
weighted update has the same finite-antiderivative structure,
using only the already verified second and third ratios.
-/
namespace AdS4CFT3.MellinOddKKNewtonTopFiveRatios
open MellinOddKKNewtonDeficitRecurrence (deficit)
open MellinOddKKNewtonTopFiveSteps (kernel)
open MellinOddKKNewtonTopThreeRatios (numerator)
open MellinOddKKNewtonTopThreeSteps (top)
noncomputable section

def R4 (z M d:ℚ):ℚ:=d*(d-1)*
  (M^4*d^2-5*M^4*d+6*M^4-8*M^3*d^3+38*M^3*d^2-12*M^3*d*z-62*M^3*d+24*M^3*z+36*M^3+
   24*M^2*d^4-132*M^2*d^3+36*M^2*d^2*z+263*M^2*d^2-12*M^2*d*z^2-120*M^2*d*z-223*M^2*d+
   36*M^2*z^2+108*M^2*z+66*M^2-32*M*d^5+232*M*d^4-620*M*d^3+48*M*d^2*z^2+60*M*d^2*z+
   738*M*d^2-132*M*d*z^2-180*M*d*z-358*M*d+24*M*z^3+108*M*z^2+132*M*z+36*M+
   16*d^6-160*d^5-48*d^4*z+636*d^4-48*d^3*z^2+312*d^3*z-1280*d^3+
   276*d^2*z^2-732*d^2*z+1364*d^2+24*d*z^3-492*d*z^2+732*d*z-720*d+
   12*z^4-24*z^3+276*z^2-264*z+144)/24

theorem increment4 (z M d:ℚ):
    R4 z M (d+1)=R4 z M d-kernel z M d (2*d-2)*numerator z M d-(M-4*d+5)*R3 z M d:=by
  unfold R4 kernel numerator R3
  ring

theorem ratio_four {z:ℚ} (hz:0<z) (M D:ℕ):
    2*(D:ℚ)*(2*(D:ℚ)-1)*(2*(D:ℚ)-2)*(2*(D:ℚ)-3)*deficit z M D 4=
      R4 z M D*deficit z M D 0:=by
  induction D with
  | zero=>norm_num [deficit,R4]
  | succ d ih=>
    by_cases E:d=0
    · subst d;norm_num [deficit,R4]
    · have D0:1≤d:=by omega
      have S:=MellinOddKKNewtonTopFiveSteps.four hz M d D0
      have T:=top hz M d
      have O2:=MellinOddKKNewtonTopThreeRatios.ratio_two hz M d
      have O3:=ratio_three hz M d
      apply (mul_left_inj' (show (z+(d:ℚ))^2≠0 by positivity)).mp
      push_cast
      rw [increment4]
      linear_combination ((2*(d:ℚ)+2)*(2*(d:ℚ)+1)*(2*(d:ℚ))*(2*(d:ℚ)-1))*S-
        (R4 z M d-kernel z M d (2*(d:ℚ)-2)*numerator z M d-((M:ℚ)-4*(d:ℚ)+5)*R3 z M d)*T+
        ((2*(d:ℚ)+2)*(2*(d:ℚ)+1))*kernel z M d (2*(d:ℚ)-2)*O2+
        ((2*(d:ℚ)+2)*(2*(d:ℚ)+1))*((M:ℚ)-4*(d:ℚ)+5)*O3-
        ((2*(d:ℚ)+2)*(2*(d:ℚ)+1))*ih

#print axioms ratio_four
end
end AdS4CFT3.MellinOddKKNewtonTopFiveRatios
