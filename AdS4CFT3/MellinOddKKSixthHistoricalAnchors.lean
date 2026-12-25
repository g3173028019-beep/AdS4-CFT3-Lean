import AdS4CFT3.MellinOddKKSixthAncestorInsertion
import AdS4CFT3.MellinOddKKSixthHeldOutCharge
/-! # Reuse the p=3 and p=47 physical source, without new evaluations
This small source adapter points at checkpoint45's two kernel-checked
physical slices; it supplies any still-missing sixth row with the
two excluded interpolation samples. -/
namespace AdS4CFT3.MellinOddKKSixthHistoricalAnchors
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint)
theorem base {q l:ℕ} (on:q+l=6) : meshPoint table q l 1 :=
  MellinOddKKSixthAncestorInsertion.anchor_from (p:=3) (by decide) (MellinOddKKSixthPhysicalSlice.edge on)
theorem held_out {q l:ℕ} (on:q+l=6) : meshPoint table q l 45 :=
  MellinOddKKSixthAncestorInsertion.anchor_from (p:=47) (by decide) (MellinOddKKSixthHeldOutCharge.checked on)
end AdS4CFT3.MellinOddKKSixthHistoricalAnchors
