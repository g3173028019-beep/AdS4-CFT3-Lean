import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryMissingRow1
open MellinOddKKFifthRadialChargeFivePrimaryBalanceData
open MellinOddKKFifthRadialChargeFivePrimaryParts
open MellinOddKKFifthRadialChargeFivePrimaryData
open MellinOddKKRelativeWeightShiftProducts (spinProduct)
noncomputable section
/-! Actual original missing signed row, directly using existing verified factor equalities.
The literal product-of-fractions form avoids deriving a new named quotient conversion. -/
theorem row (J:ℚ):term15 J=(((((J + 9/2)*(J + 11/2))*((J + 13/2)*(J + 15/2))*((J + 17/2)*(J + 19/2)))/(((J + 6)*(16*J + 80))*((J + 8)*(16*J + 112))*((J + 10)*(16*J + 144))))*((28*((J+2*3) + 9/2)*((J+2*3)^2 + 10*(J+2*3) + 25/2))/(9*(2*(J+2*3) + 3)*(2*(J+2*3) + 10)*(2*(J+2*3) + 17)))*(((-(J+2*3))*((J+2*3) + 10)*((J+2*3) + 11)*((J+2*3) - 1*1)*((J+2*3) - 1*2)*((J+2*3) - 1*3)*((J+2*3) - 1*4)*((J+2*3) - 1*5)*(44*(J+2*3)^2 + 352*(J+2*3) + 545))/(((J+2*3) + 6)*(2*(J+2*3) + 21)*(2*(J+2*3) - 1*1)*(2*(J+2*3) - 1*3)*(2*(J+2*3) - 1*5)*(264*(J+2*3) + 528)))):=by
  unfold term15 ancestor
  simp only [Nat.cast_ofNat,S3_exact,old1Eq,w13Eq,S3Num,spin0Num,spin1Num,spin2Num,S3Den,spin0Den,spin1Den,spin2Den,old1Num,old1Den,w13Num,w13Den]

#print axioms row
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryMissingRow1
