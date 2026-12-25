import AdS4CFT3.MellinOddKKThirdRadialActualFormulaCore
import AdS4CFT3.MellinOddKKNormalizedPhysicalRecurrenceCore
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

/-- The precise named historical normalized_actual export; no
new primary result or supplied physical answer is assumed. -/
def SavedFormula : Prop :=
  ∀(p l:ℕ),1<(p:ℚ)→normalized p 3 l=MellinOddKKThirdRadialActualFormula.third p l

theorem actual_residue_from_saved (E:SavedFormula) (p l:ℕ) (hp:1<(p:ℚ)):
    normalized p 3 l=residue (a₀ p) (2*l:ℕ):=by
  have A0:0<a₀ (p:ℚ):=by unfold a₀;linarith
  rw [E p l hp]
  unfold MellinOddKKThirdRadialActualFormula.third
  dsimp only
  rw [rate3 A0,spin1 A0,spin2 A0,spin3 A0,
    same3 p 0 l hp,next3 p 0 l hp,third3 p 0 l hp,fourth3 p 0 l hp,
    same2 p 1 l hp,next2 p 1 l,third2 p 1 l,same1 p 2 l hp,next1 p 2 l]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero]
  unfold residue MellinOddKKThirdRadialPrimaryFactor.source
    MellinOddKKThirdRadialPrimaryFactor.subLeading MellinOddKKThirdRadialPrimaryFactor.subFirst
    MellinOddKKThirdRadialPrimaryFactor.subSecond
  push_cast
  ring

theorem actual_from_saved (E:SavedFormula) (p l:ℕ) (hp:1<(p:ℚ)):
    normalized p 3 l=closed (a₀ p) (2*l:ℕ):=by
  rw [actual_residue_from_saved E p l hp,MellinOddKKThirdRadialPrimaryFactorCombine.reduced (by unfold a₀;linarith)
    (Nat.cast_nonneg (α:=ℚ) (2*l))]

#print axioms actual_from_saved
end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryAttachment
