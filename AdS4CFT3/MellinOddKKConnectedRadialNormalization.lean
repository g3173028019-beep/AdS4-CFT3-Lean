import AdS4CFT3.MellinOddKKConnectedChargeData
import AdS4CFT3.MellinOddKKSixthTriangle
/-! # Compactified external charge and spin-normalized raw radial response
This normalization sets the zero radial moment to one, and keeps the
factorials of the moment generating series distinct from the physical
spin normalization of the primary coefficients. -/
namespace AdS4CFT3.MellinOddKKConnectedRadialNormalization
open MellinOddKKSixthTriangle (table)
def raw (p:ℚ) (q l:ℕ) : ℚ := if q=0 then 1 else (q.factorial:ℚ)*table p q l/table p 0 l
def Match (q l:ℕ) : Prop := ∀p:ℚ,1<p→
  MellinOddKKConnectedChargeData.chart q l ((p:ℝ)⁻¹) = ((p:ℝ)⁻¹)^q*(raw p q l:ℝ)
theorem base (l:ℕ) : Match 0 l := by
  intro p hp
  simp [MellinOddKKConnectedChargeData.chart,MellinOddKKConnectedChargeData.numerator,
    MellinOddKKConnectedChargeData.denominator,MellinMixedKKAngularMomentPrimitive.eval,raw]
end AdS4CFT3.MellinOddKKConnectedRadialNormalization
