import AdS4CFT3.D4CollectiveTwoLensTrace

/-! # Sharp failures of weaker Weyl-invariant measurements

A single-brane separating family need not separate a sum of two
classical branes after taking a trace. For *every* positive k the
charge-k traces cancel exactly on a nonzero half-phase pair while
some two-trace measurement is nonzero. At level one even adding
every same-coordinate quadratic trace does not fix the pairing of
flavors: an explicit mixed color trace detects the wrong pairing.
These are verified examples on the actual diagonal field matrices. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveTwoLensWitness
open D4CollectiveSupercurrentColor (F)
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveTwoLensTrace (Slot probe oneTrace twoTrace first second one_measures two_measures)
open D4CollectiveLensSeparators (table mode_entry pivot_power holomorphic_charge)

theorem first_order_fails (d : ℕ) {a : V} (live : a≠0) :
    ∃ b : V,(∀ p,oneTrace d a b p=oneTrace d 0 0 p) ∧
      (∃ p,twoTrace d a b p p≠twoTrace d 0 0 p p) ∧
      ¬D4CollectiveHopfGap.sameOrbifold (d+1) a 0 := by
  let c:=D4CollectiveHopfGap.halfStep (d+1)
  let b:V:=fun i=>c*a i
  have pow:c^(d+1)= -1:=D4CollectiveHopfGap.halfStep_power (by omega)
  have flipped (p : Slot):probe d b p= -probe d a p:=by
    unfold probe b;rw [holomorphic_charge,pow,neg_one_smul];rfl
  have zero (p : Slot):probe d 0 p=0:=by simp [probe,mode_entry]
  refine ⟨b,?_,?_,?_⟩
  · intro p;rw [one_measures,one_measures,first,first,flipped,zero];ring
  · obtain ⟨j,hj⟩:=D4CollectiveCSDiagonalVacua.nonzero_slot live
    let p:Slot:=(j,j)
    have val:probe d a p=(a j)^(d+1):=pivot_power _ _ _
    refine ⟨p,?_⟩
    rw [two_measures,two_measures,second,second,flipped,zero,val]
    have n:=pow_ne_zero (d+1) hj
    have nz:2*((a j)^(d+1))^2≠0:=mul_ne_zero (by norm_num) (pow_ne_zero _ n)
    intro eq;apply nz;linear_combination eq
  · intro eq
    have h:table d a=table d 0:=(D4CollectiveLensSeparators.separates d _ _).mpr eq
    rw [(D4CollectiveLensSeparators.vertex d 0).mpr rfl] at h
    exact live ((D4CollectiveLensSeparators.vertex d a).mp h)

def A : V := ![1,2,0,0]
def B : V := ![3,4,0,0]
def Cc : V := ![1,4,0,0]
def D : V := ![3,2,0,0]

theorem all_unmixed_agree :
    (∀ p,oneTrace 0 A B p=oneTrace 0 Cc D p) ∧
      (∀ p,twoTrace 0 A B p p=twoTrace 0 Cc D p p) := by
  constructor
  · rintro ⟨i,j⟩;fin_cases i <;> norm_num [one_measures,first,probe,mode_entry,A,B,Cc,D]
  · rintro ⟨i,j⟩;fin_cases i <;> norm_num [two_measures,second,probe,mode_entry,A,B,Cc,D]

theorem mixed_separates :
    twoTrace 0 A B (0,0) (1,1)=14 ∧ twoTrace 0 Cc D (0,0) (1,1)=10 := by
  norm_num [two_measures,second,probe,mode_entry,A,B,Cc,D]

/-- The mismatch is not a labeling artifact: no Weyl permutation
plus allowed phase changes can intertwine these data. -/
theorem not_the_same_pair :
    ¬((D4CollectiveHopfGap.sameOrbifold 1 A Cc ∧ D4CollectiveHopfGap.sameOrbifold 1 B D) ∨
      (D4CollectiveHopfGap.sameOrbifold 1 A D ∧ D4CollectiveHopfGap.sameOrbifold 1 B Cc)) := by
  intro h
  obtain ⟨_,q⟩:=(D4CollectiveTwoLensTrace.exact_unordered 0 A B Cc D).mpr h
  have wrong:=q (0,0) (1,1)
  rw [mixed_separates.1,mixed_separates.2] at wrong
  norm_num at wrong

end AdS4CFT3.D4CollectiveTwoLensWitness
#print axioms AdS4CFT3.D4CollectiveTwoLensWitness.first_order_fails
#print axioms AdS4CFT3.D4CollectiveTwoLensWitness.not_the_same_pair
