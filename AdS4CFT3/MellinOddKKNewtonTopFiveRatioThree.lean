import AdS4CFT3.MellinOddKKNewtonTopFiveSteps
import AdS4CFT3.MellinOddKKNewtonTopThreeRatios
/-!
# Exact third deficit ratio, no depth interpolation

Multiply the true third deficit by the falling top-degree
factor. Its update is a first finite difference driven by
the already proved two lower ratios. The polynomial is an
exact antiderivative of that update, with both clipped
boundary depths checked directly.
-/
namespace AdS4CFT3.MellinOddKKNewtonTopFiveRatios
open MellinOddKKNewtonDeficitRecurrence (deficit)
open MellinOddKKNewtonTopFiveSteps (kernel)
open MellinOddKKNewtonTopThreeRatios (numerator)
open MellinOddKKNewtonTopThreeSteps (top)
noncomputable section

def R1 (z M d:ℚ):ℚ:=d*(2*d-1-M)
def R3 (z M d:ℚ):ℚ:=
  -d*(d-1)*(-M+2*d-3)*
    (-M^2*d+2*M^2+4*M*d^2-5*M*d+6*M*z-4*d^3+14*d^2+6*d*z-14*d+6*z^2-6*z+4)/6

theorem R1_exact {z:ℚ} (hz:0<z) (M D:ℕ):
    2*(D:ℚ)*deficit z M D 1=R1 z M D*deficit z M D 0:=by
  have E:=MellinOddKKNewtonTopThreeRatios.ratio_one_weighted hz M D
  unfold R1
  linear_combination E

theorem increment3 (z M d:ℚ):
    R3 z M (d+1)=R3 z M d-kernel z M d (2*d-1)*R1 z M d-(M-4*d+3)*numerator z M d:=by
  unfold R3 kernel R1 numerator
  ring

theorem ratio_three {z:ℚ} (hz:0<z) (M D:ℕ):
    2*(D:ℚ)*(2*(D:ℚ)-1)*(2*(D:ℚ)-2)*deficit z M D 3=
      R3 z M D*deficit z M D 0:=by
  induction D with
  | zero=>norm_num [deficit,R3]
  | succ d ih=>
    by_cases E:d=0
    · subst d;norm_num [deficit,R3]
    · have D0:1≤d:=by omega
      have S:=MellinOddKKNewtonTopFiveSteps.three hz M d D0
      have T:=top hz M d
      have O1:=R1_exact hz M d
      have O2:=MellinOddKKNewtonTopThreeRatios.ratio_two hz M d
      apply (mul_left_inj' (show (z+(d:ℚ))^2≠0 by positivity)).mp
      push_cast
      rw [increment3]
      linear_combination ((2*(d:ℚ)+2)*(2*(d:ℚ)+1)*(2*(d:ℚ)))*S-
        (R3 z M d-kernel z M d (2*(d:ℚ)-1)*R1 z M d-((M:ℚ)-4*(d:ℚ)+3)*numerator z M d)*T+
        ((2*(d:ℚ)+2)*(2*(d:ℚ)+1))*kernel z M d (2*(d:ℚ)-1)*O1+
        ((2*(d:ℚ)+2)*(2*(d:ℚ)+1))*((M:ℚ)-4*(d:ℚ)+3)*O2-
        ((2*(d:ℚ)+2)*(2*(d:ℚ)+1))*ih

#print axioms ratio_three
end
end AdS4CFT3.MellinOddKKNewtonTopFiveRatios
