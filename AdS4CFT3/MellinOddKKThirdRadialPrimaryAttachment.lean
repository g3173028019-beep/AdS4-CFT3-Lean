import AdS4CFT3.MellinOddKKThirdRadialPrimaryAttachmentCore
import AdS4CFT3.MellinOddKKThirdRadialActualFormula
import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorCombine
import AdS4CFT3.MellinOddKKThirdRadialRelativeClosed
/-!
# Third-inward all-spin primary attachment to the original Ward equation

Use the original independently solved normalized q=0,1,2 towers
and the nine exact physical ancestor transfers. The factored
rational identity supplies the complete third-inward normalized
primary. All clipped low spins have separate actual proofs.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryAttachment
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKNormalizedPhysicalRecurrence (normalized)
open MellinOddKKThirdRadialPrimaryFactor (residue closed)
open MellinOddKKThirdRadialRelativeClosed
noncomputable section

theorem actual_residue (p l:ℕ) (hp:1<(p:ℚ)):
    normalized p 3 l=residue (a₀ p) (2*l:ℕ):=
  actual_residue_from_saved MellinOddKKThirdRadialActualFormula.normalized_actual p l hp

theorem actual (p l:ℕ) (hp:1<(p:ℚ)):
    normalized p 3 l=closed (a₀ p) (2*l:ℕ):=
  actual_from_saved MellinOddKKThirdRadialActualFormula.normalized_actual p l hp

#print axioms actual
end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryAttachment
