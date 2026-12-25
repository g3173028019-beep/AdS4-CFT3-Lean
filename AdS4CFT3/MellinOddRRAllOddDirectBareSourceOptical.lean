import AdS4CFT3.MellinOddRRAllOddDirectPhysicalAncestorContractions
/-!
# All-order bare-source optical sewing identity with no unknown primary

Replace every independent tree primary by its exact finite
ancestor inverse acting on the original bare CFT source.
The squared gravity insertion and the positive free Gram
norm keep their original physical definitions. This gives
an explicit direct tree-square expression built exclusively
from actual bare poles, true Ward transfers and calibrated
normalizations. Matching all independent RR primaries is
equivalent to the resulting direct triangular bare-source
sewing identity. No bare-source sewing equality is assumed.
-/
namespace AdS4CFT3.MellinOddRRAllOddDirectBareSourceOptical
open Finset
open MellinOddKKChargeReadout (a₀)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKAllDepthRelativePrimary (headRatio)
open MellinOddRRAllOddUniversalTreeLeading (leadRatio)
open MellinOddRRAllOddUniversalTreeNormLadders (normRatio)
open MellinOddRRAllOddDirectPhysicalAncestorContractions (tree rr rrWeight tree_exact rr_exact)
open MellinOddKKFiniteAncestorInverse (applyAncestor)
open MellinOddRRAllOddPrimaryRecurrence (solve)
open MellinOddRRAllOddTreeCut (prediction)
noncomputable section

def vertex (r b l:ℕ):ℚ:=
  gravity b/gravity 0*leadRatio b (2*l)*
    (tree (2*b+3) (r-b) l/headRatio (2*(b:ℚ)+3) (r-b) (2*l))

theorem vertex_exact (r b l:ℕ):
    MellinOddRRAllOddAllDepthRelativeTree.vertexRatio r b l=vertex r b l:=by
  unfold MellinOddRRAllOddAllDepthRelativeTree.vertexRatio
    MellinOddKKAllDepthRelativePrimary.gain vertex
  rw [tree_exact]
  push_cast
  rfl

def square (r l:ℕ):ℚ:=∑b∈range (r+1),vertex r b l^2/normRatio r b (2*l)

theorem square_exact (r l:ℕ):
    MellinOddRRAllOddAllDepthRelativeTree.relative r l=square r l:=by
  unfold MellinOddRRAllOddAllDepthRelativeTree.relative square
  apply sum_congr rfl
  intro b _
  rw [vertex_exact]

def target (r l:ℕ):ℚ:=headRatio 3 r (2*l)*square r l

theorem direct_iff (r l:ℕ):solve r l=prediction r l ↔ rr r l=target r l:=by
  rw [MellinOddRRAllOddAllDepthRelativeOpticalCriterion.exact_iff,rr_exact,square_exact,target]

theorem raw_iff:
    (∀r l,solve r l=prediction r l) ↔
      ∀r l,MellinOddRRAllOddAllDepthNormalizedSolve.rawRatio r l=
        target r l+applyAncestor rrWeight target r l:=by
  constructor
  · intro H r l
    have E:(MellinOddRRAllOddAllDepthNormalizedSolve.coefficient)=target:=by
      funext i k
      rw [rr_exact]
      exact (direct_iff i k).1 (H i k)
    have R:=MellinOddRRAllOddDirectPhysicalAncestorContractions.rr_relation r l
    rw [E] at R
    linear_combination -R
  · intro H r
    induction r using Nat.strong_induction_on with
    | ind r IH=>
      intro l
      apply (MellinOddRRAllOddAllDepthRelativeOpticalCriterion.exact_iff r l).2
      rw [square_exact]
      change MellinOddRRAllOddAllDepthNormalizedSolve.coefficient r l=target r l
      rw [MellinOddRRAllOddDirectPhysicalAncestorContractions.rr_relation,H r l]
      have E:applyAncestor rrWeight MellinOddRRAllOddAllDepthNormalizedSolve.coefficient r l=
          applyAncestor rrWeight target r l:=by
        unfold applyAncestor
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro k _
        have T:rr i.val (l+k)=target i.val (l+k):=(direct_iff i.val (l+k)).1 (IH i.val i.isLt (l+k))
        rw [rr_exact,T]
      rw [E,add_sub_cancel_right]

theorem physical_iff (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g):
    (∀r l,g r l=prediction r l) ↔
      ∀r l,MellinOddRRAllOddAllDepthNormalizedSolve.rawRatio r l=
        target r l+applyAncestor rrWeight target r l:=by
  simp_rw [MellinOddRRAllOddPrimaryRecurrence.inferred g E]
  exact raw_iff

#print axioms physical_iff
end
end AdS4CFT3.MellinOddRRAllOddDirectBareSourceOptical
