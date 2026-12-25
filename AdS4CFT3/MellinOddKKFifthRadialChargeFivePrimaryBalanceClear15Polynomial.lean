import Mathlib.Tactic.Ring
/-!
# Exact independent arithmetic in the original shifted p5 q5 ancestor 15
The statement contains the literal expanded original numerator
and original reduced numerator times cancellation factor.
All physical named definitions remain in their source modules.
The actual physical equality reattaches this pure arithmetic proof.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceClear15Polynomial
theorem polynomial15 (J:ℚ):
    (((J + 9/2)*(J + 11/2))*((J + 13/2)*(J + 15/2))*((J + 17/2)*(J + 19/2)))*(28*((J+2*3) + 9/2)*((J+2*3)^2 + 10*(J+2*3) + 25/2))*((-(J+2*3))*((J+2*3) + 10)*((J+2*3) + 11)*((J+2*3) - 1*1)*((J+2*3) - 1*2)*((J+2*3) - 1*3)*((J+2*3) - 1*4)*((J+2*3) - 1*5)*(44*(J+2*3)^2 + 352*(J+2*3) + 545))=
    (-7*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 16)*(J + 17)*(2*J + 13)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J^2 + 44*J + 217)*(44*J^2 + 880*J + 4241))*((J + 5)*(J + 6)*(2*J + 9)*(2*J + 11)*(2*J + 15)/64):=by
  ring
#print axioms polynomial15
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceClear15Polynomial
