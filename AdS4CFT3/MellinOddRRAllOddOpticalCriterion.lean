import AdS4CFT3.MellinOddRRAllOddTreeCut
/-!
# Exact all-depth optical criterion for the physical odd RR cut

The independently defined tree-square prediction is compared
to the already derived literal all-r RR angular readout.
There is no assumption of a match in this theorem: it proves
the precise necessary and sufficient rational triangular
identity for a match. A new shell can be attached using the
same step at any depth, rather than reproducing a shell-specific
recurrence proof. The full all-depth raw identity itself remains
a separate physical obligation.
-/
namespace AdS4CFT3.MellinOddRRAllOddOpticalCriterion
open Finset
open MellinOddRRAllOddPrimaryRecurrence (solve absHead absTransfer head_pos)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddTreeCut (prediction)
noncomputable section

def ancestors (r l:ℕ):ℚ:=
    ∑i:Fin r,∑k∈range (r-i.val+1),prediction i.val (l+k)*absTransfer i.val (2*(l+k)) (r-i.val) (2*l)

/-- A raw source identity, independent of any inferred primary
spectrum. The finite ancestor band is the actual Ward support. -/
def RawIdentity (r l:ℕ):Prop:=
    rawSpin r (2*l)=ancestors r l+prediction r l*absHead r (2*l)

theorem step_iff (r l:ℕ) (H:∀i<r,∀j:ℕ,solve i j=prediction i j):
    solve r l=prediction r l ↔ RawIdentity r l:=by
  have A:(∑i:Fin r,∑k∈range (r-i.val+1),solve i.val (l+k)*
      absTransfer i.val (2*(l+k)) (r-i.val) (2*l))=ancestors r l:=by
    unfold ancestors
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro k hk
    rw [H i.val i.isLt (l+k)]
  rw [solve,A,div_eq_iff (head_pos r (2*l)).ne']
  unfold RawIdentity
  constructor
  · intro T
    linear_combination T
  · intro T
    linear_combination T

theorem raw_iff_all:
    (∀r l:ℕ,RawIdentity r l) ↔ (∀r l:ℕ,solve r l=prediction r l):=by
  constructor
  · intro R r
    induction r using Nat.strong_induction_on with
    | ind r ih=>
      intro l
      exact (step_iff r l (fun i h j=>ih i h j)).2 (R r l)
  · intro M r l
    exact (step_iff r l (fun i _ j=>M i j)).1 (M r l)

/-- The physically expanding coefficient family matches every
charge-resolved tree cut exactly iff the independent raw
rational identity holds at every shell and spin. -/
theorem physical_iff (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g):
    (∀r l:ℕ,RawIdentity r l) ↔ (∀r l:ℕ,g r l=prediction r l):=by
  rw [raw_iff_all]
  constructor
  · intro H r l
    rw [MellinOddRRAllOddPrimaryRecurrence.inferred g E r l,H]
  · intro H r l
    rw [←MellinOddRRAllOddPrimaryRecurrence.inferred g E r l,H]

#print axioms step_iff
#print axioms raw_iff_all
#print axioms physical_iff
end
end AdS4CFT3.MellinOddRRAllOddOpticalCriterion
