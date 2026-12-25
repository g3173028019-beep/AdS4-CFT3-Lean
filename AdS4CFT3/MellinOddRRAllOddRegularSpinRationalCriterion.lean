import AdS4CFT3.MellinOddKKRegularSpinRationalSpectrum
import AdS4CFT3.MellinOddRRAllOddRegularSpinRationalSolve
import AdS4CFT3.MellinOddRRAllOddAllDepthRelativeOpticalCriterion
/-!
# Independent rational-function optical criterion for regular even spin

At every fixed odd shell, the two physical algorithms define
rational functions of an explicit variable J. The full all-spin
identity at regular even spin is equivalent to equality of
their rational values. All normalization shifts are represented
by depth-length products. Exceptional clipped spins are
covered by the original all-depth algorithm, not by extending
these rational functions outside the physical regular domain.
-/
namespace AdS4CFT3.MellinOddRRAllOddRegularSpinRationalCriterion
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFiniteTwistCutFrame (gravity free)
open MellinOddKKRegularSpinRationalSpectrum (gain head head_exact)
open MellinOddRRAllOddTreeCut (prediction)
open MellinOddRRAllOddPrimaryRecurrence (solve)
noncomputable section

def ladder (a J:ℚ) (s:ℕ):ℚ:=poch (a+J) s/poch a s

def normRatio (r b:ℕ) (J:ℚ):ℚ:=
  free r b/(8/7)*
    (ladder (3/2) J r*ladder 6 J (2*r)*ladder (11/2) J (r+b)/
      (ladder (11/2) J (2*r)*ladder 5 J r*ladder (3/2) J (r-b)))

def leadRatio (b:ℕ) (J:ℚ):ℚ:=ladder (3/2) J b/ladder 2 J b

theorem norm_exact (r b J:ℕ):
    MellinOddRRAllOddUniversalTreeNormLadders.normRatio r b J=normRatio r b J:=rfl

theorem lead_exact (b J:ℕ):
    MellinOddRRAllOddUniversalTreeLeading.leadRatio b J=leadRatio b J:=rfl

def vertexRatio (r b:ℕ) (J:ℚ):ℚ:=
    gravity b/gravity 0*leadRatio b J*gain (2*(b:ℚ)+3) J (r-b)

theorem vertex_exact (r b l:ℕ) (H:r≤l):
    MellinOddRRAllOddAllDepthRelativeTree.vertexRatio r b l=vertexRatio r b (2*l:ℕ):=by
  have P:1<((2*b+3:ℕ):ℚ):=by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) b]
  unfold MellinOddRRAllOddAllDepthRelativeTree.vertexRatio vertexRatio
    MellinOddKKAllDepthRelativePrimary.gain gain
  rw [MellinOddKKRegularSpinRationalSpectrum.coefficient_exact (2*b+3) (r-b) l P (by omega),
    head_exact,lead_exact]
  push_cast
  rfl

def relativeTree (r:ℕ) (J:ℚ):ℚ:=
  ∑b∈range (r+1),vertexRatio r b J^2/normRatio r b J

theorem tree_exact (r l:ℕ) (H:r≤l):
    MellinOddRRAllOddAllDepthRelativeTree.relative r l=relativeTree r (2*l:ℕ):=by
  unfold MellinOddRRAllOddAllDepthRelativeTree.relative relativeTree
  apply sum_congr rfl
  intro b _
  rw [vertex_exact r b l H,norm_exact]

theorem optical_iff (r l:ℕ) (H:r≤l):solve r l=prediction r l ↔
    MellinOddRRAllOddRegularSpinRationalSolve.coefficient r (2*l:ℕ)=
       head 3 (2*l:ℕ) r*relativeTree r (2*l:ℕ):=by
  rw [MellinOddRRAllOddAllDepthRelativeOpticalCriterion.exact_iff,
    MellinOddRRAllOddRegularSpinRationalSolve.actual r l H,head_exact,tree_exact r l H]

theorem physical_iff (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g)
    (r l:ℕ) (H:r≤l):g r l=prediction r l ↔
    MellinOddRRAllOddRegularSpinRationalSolve.coefficient r (2*l:ℕ)=
       head 3 (2*l:ℕ) r*relativeTree r (2*l:ℕ):=by
  rw [MellinOddRRAllOddPrimaryRecurrence.inferred g E]
  exact optical_iff r l H

#print axioms physical_iff
end
end AdS4CFT3.MellinOddRRAllOddRegularSpinRationalCriterion
