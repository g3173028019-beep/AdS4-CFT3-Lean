import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthThree
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthThree
import AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSix
/-!
# Separate numerical readback in the interior of the τ=21 Ward shell

The two third-depth values and the penultimate p=7 value come
from three adaptive analytic contractions, not from solving the
weighted sum of their squares. This fixes a definite one-loop
spectral summand but does not say the remaining charges/spins
have been independently measured.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneInteriorReadback
open MellinOddKKTwentyOneSourceGrid (grid3 grid5 grid7)
open MellinOddKKHigherRowCertificate (trial)

theorem original : trial grid3 3 3 6=68493955/2475252 ∧
    trial grid5 5 3 5=2873906728/25783875 ∧
    trial grid7 7 6 1=841821938884/360401275:=
  ⟨MellinOddKKTwentyOneCharge3DepthThree.original,
   MellinOddKKTwentyOneCharge5DepthThree.original,
   MellinOddKKTwentyOneCharge7DepthSix.original⟩

theorem seven_square (density:ℚ):
    density*(trial grid7 7 6 1)^2=
      density*(841821938884:ℚ)^2/(360401275:ℚ)^2:=by
  rw [original.2.2,div_pow];ring

#print axioms original
end AdS4CFT3.MellinOddKKTwentyOneInteriorReadback
