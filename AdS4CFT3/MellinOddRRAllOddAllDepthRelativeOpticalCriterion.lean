import AdS4CFT3.MellinOddRRAllOddAllDepthRelativeTree
import AdS4CFT3.MellinOddRRAllOddAllDepthOpticalCriterion
/-!
# Fully normalized independent physical optical criterion at every odd twist

The physical absolute source and first-shell head are nonzero.
After cancellation, the original equality of the independent
RR coefficient and absolute tree-square cut is equivalent to
one depth-size rational identity. All growing-spin rising
ladders are eliminated from its two coefficient algorithms.
This is the precise remaining all-orders optical equality,
not asserted from the verified finite collection of shells.
-/
namespace AdS4CFT3.MellinOddRRAllOddAllDepthRelativeOpticalCriterion
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKAllDepthRelativePrimary (headRatio)
open MellinOddRRAllOddAllDepthNormalizedSolve (coefficient)
open MellinOddRRAllOddAllDepthRelativeTree (relative)
open MellinOddRRAllOddPrimaryRecurrence (absHead solve head_pos)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddTreeCut (prediction)
noncomputable section

theorem raw_pos (l:ℕ):0<rawSpin 0 (2*l):=by
  rw [MellinOddRRAllOddLowSpinExact.raw0]
  unfold MellinOddRROddSevenTreeNormalization.shape
  have P:0<poch (7/2) (2*l):=positive (by norm_num) _
  have Q:0<poch 3 (2*l):=positive (by norm_num) _
  positivity

theorem abs_heads (r J:ℕ):absHead r J=absHead 0 J*headRatio 3 r J:=by
  unfold absHead
  rw [MellinOddKKAllDepthRelativePrimary.heads (p:=3) (by norm_num)]
  ring

theorem exact_iff (r l:ℕ):solve r l=prediction r l ↔
    coefficient r l=headRatio 3 r (2*l)*relative r l:=by
  rw [MellinOddRRAllOddAllDepthNormalizedSolve.solve_exact,
    MellinOddRRAllOddAllDepthRelativeTree.actual r l,
    div_eq_iff (head_pos r (2*l)).ne',abs_heads]
  have E:prediction 0 l*relative r l*(absHead 0 (2*l)*headRatio 3 r (2*l))=
      rawSpin 0 (2*l)*(headRatio 3 r (2*l)*relative r l):=by
    rw [MellinOddRRAllOddSecondShellOptical.raw0_product]
    ring
  rw [E]
  exact ⟨fun H=>mul_left_cancel₀ (raw_pos l).ne' H,fun H=>congrArg _ H⟩

theorem physical_iff (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g) (r l:ℕ):
    g r l=prediction r l ↔coefficient r l=headRatio 3 r (2*l)*relative r l:=by
  rw [MellinOddRRAllOddPrimaryRecurrence.inferred g E]
  exact exact_iff r l

#print axioms physical_iff
end
end AdS4CFT3.MellinOddRRAllOddAllDepthRelativeOpticalCriterion
