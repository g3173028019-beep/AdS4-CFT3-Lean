import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryData
/-! Exact original bare source with original short physical radial weights. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKSixthRadialChargeThreePrimaryData
noncomputable section

-- Keep the already verified large physical functions opaque to the
-- local proof elaborator. Only their exact equality statements are needed.
attribute [local irreducible] MellinOddKKClosedProjectedRecurrence.exactSource
attribute [local irreducible] MellinOddKKCollinearDirectIncoming.weight
attribute [local irreducible] MellinOddKKSixthRadialClosedSource.reducedSix
attribute [local irreducible] MellinOddKKRelativeWeightShiftProducts.radialProduct
attribute [local irreducible] MellinOddKKSixthRadialChargeThreePrimaryData.raw

theorem source (l:ℕ):exactSource 3 6 l=weight (7/2) (2*l)*raw (2*l:ℕ):=by
  rw [MellinOddKKSixthRadialClosedSource.actual (by norm_num:1<(3:ℚ)) l,
    show a₀ (3:ℚ)=7/2 by norm_num [a₀]]
  have T:weight ((7/2:ℚ)+6) (2*l)=
      weight (7/2) (2*l)*MellinOddKKRelativeWeightShiftProducts.radialProduct (7/2) (2*l:ℕ) 6:=by
    simpa only [Nat.cast_ofNat] using
      MellinOddKKRelativeWeightShiftProducts.radial (by norm_num:0<(7/2:ℚ)) (2*l) 6
  rw [T]
  simp only [raw,mul_assoc]

#print axioms source
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActual
