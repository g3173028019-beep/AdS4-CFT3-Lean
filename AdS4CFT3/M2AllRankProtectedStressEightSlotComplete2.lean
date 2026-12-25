import AdS4CFT3.M2AllRankProtectedStressEightSlotTable
/-! Completeness for actual labeled cross sewings whose slot zero is
paired with slot 2. The involution forces the remaining finite branches. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot
set_option maxHeartbeats 4000000 in
theorem complete_first2 (m:CrossSewing) (h0:m.val.val 0=2):
    ∃k:Fin 60, ∀i:Fin 8, m.val.val i=row k i:=by
  have h2:m.val.val 2=0:=(congrArg m.val.val h0).symm.trans (m.val.property.1 0)
  generalize h1 : m.val.val 1 = j1
  fin_cases j1
  · exact (m.property 1 (by rw [h1]; rfl)).elim
  · exact (m.property 1 (by rw [h1]; rfl)).elim
  · exact ((by decide : (1:Fin 8) ≠ 0) (m.val.val.injective (h1.trans h0.symm))).elim
  · have h3 : m.val.val 3=1:=(congrArg m.val.val h1).symm.trans (m.val.property.1 1)
    generalize h4 : m.val.val 4 = j4
    fin_cases j4
    · exact ((by decide : (4:Fin 8) ≠ 2) (m.val.val.injective (h4.trans h2.symm))).elim
    · exact ((by decide : (4:Fin 8) ≠ 3) (m.val.val.injective (h4.trans h3.symm))).elim
    · exact ((by decide : (4:Fin 8) ≠ 0) (m.val.val.injective (h4.trans h0.symm))).elim
    · exact ((by decide : (4:Fin 8) ≠ 1) (m.val.val.injective (h4.trans h1.symm))).elim
    · exact (m.property 4 (by rw [h4]; rfl)).elim
    · exact (m.property 4 (by rw [h4]; rfl)).elim
    · have h6 : m.val.val 6=4:=(congrArg m.val.val h4).symm.trans (m.val.property.1 4)
      generalize h5 : m.val.val 5 = j5
      fin_cases j5
      · exact ((by decide : (5:Fin 8) ≠ 2) (m.val.val.injective (h5.trans h2.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 3) (m.val.val.injective (h5.trans h3.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 0) (m.val.val.injective (h5.trans h0.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 1) (m.val.val.injective (h5.trans h1.symm))).elim
      · exact (m.property 5 (by rw [h5]; rfl)).elim
      · exact (m.property 5 (by rw [h5]; rfl)).elim
      · exact ((by decide : (5:Fin 8) ≠ 4) (m.val.val.injective (h5.trans h4.symm))).elim
      · have h7 : m.val.val 7=5:=(congrArg m.val.val h5).symm.trans (m.val.property.1 5)
        refine ⟨0,?_⟩
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact h7
    · have h7 : m.val.val 7=4:=(congrArg m.val.val h4).symm.trans (m.val.property.1 4)
      generalize h5 : m.val.val 5 = j5
      fin_cases j5
      · exact ((by decide : (5:Fin 8) ≠ 2) (m.val.val.injective (h5.trans h2.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 3) (m.val.val.injective (h5.trans h3.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 0) (m.val.val.injective (h5.trans h0.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 1) (m.val.val.injective (h5.trans h1.symm))).elim
      · exact (m.property 5 (by rw [h5]; rfl)).elim
      · exact (m.property 5 (by rw [h5]; rfl)).elim
      · have h6 : m.val.val 6=5:=(congrArg m.val.val h5).symm.trans (m.val.property.1 5)
        refine ⟨1,?_⟩
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact h7
      · exact ((by decide : (5:Fin 8) ≠ 4) (m.val.val.injective (h5.trans h4.symm))).elim
  · have h4 : m.val.val 4=1:=(congrArg m.val.val h1).symm.trans (m.val.property.1 1)
    generalize h3 : m.val.val 3 = j3
    fin_cases j3
    · exact ((by decide : (3:Fin 8) ≠ 2) (m.val.val.injective (h3.trans h2.symm))).elim
    · exact ((by decide : (3:Fin 8) ≠ 4) (m.val.val.injective (h3.trans h4.symm))).elim
    · exact (m.property 3 (by rw [h3]; rfl)).elim
    · exact (m.property 3 (by rw [h3]; rfl)).elim
    · exact ((by decide : (3:Fin 8) ≠ 1) (m.val.val.injective (h3.trans h1.symm))).elim
    · have h5 : m.val.val 5=3:=(congrArg m.val.val h3).symm.trans (m.val.property.1 3)
      generalize h6 : m.val.val 6 = j6
      fin_cases j6
      · exact ((by decide : (6:Fin 8) ≠ 2) (m.val.val.injective (h6.trans h2.symm))).elim
      · exact ((by decide : (6:Fin 8) ≠ 4) (m.val.val.injective (h6.trans h4.symm))).elim
      · exact ((by decide : (6:Fin 8) ≠ 0) (m.val.val.injective (h6.trans h0.symm))).elim
      · exact ((by decide : (6:Fin 8) ≠ 5) (m.val.val.injective (h6.trans h5.symm))).elim
      · exact ((by decide : (6:Fin 8) ≠ 1) (m.val.val.injective (h6.trans h1.symm))).elim
      · exact ((by decide : (6:Fin 8) ≠ 3) (m.val.val.injective (h6.trans h3.symm))).elim
      · exact (m.property 6 (by rw [h6]; rfl)).elim
      · exact (m.property 6 (by rw [h6]; rfl)).elim
    · have h6 : m.val.val 6=3:=(congrArg m.val.val h3).symm.trans (m.val.property.1 3)
      generalize h5 : m.val.val 5 = j5
      fin_cases j5
      · exact ((by decide : (5:Fin 8) ≠ 2) (m.val.val.injective (h5.trans h2.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 4) (m.val.val.injective (h5.trans h4.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 0) (m.val.val.injective (h5.trans h0.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 6) (m.val.val.injective (h5.trans h6.symm))).elim
      · exact (m.property 5 (by rw [h5]; rfl)).elim
      · exact (m.property 5 (by rw [h5]; rfl)).elim
      · exact ((by decide : (5:Fin 8) ≠ 3) (m.val.val.injective (h5.trans h3.symm))).elim
      · have h7 : m.val.val 7=5:=(congrArg m.val.val h5).symm.trans (m.val.property.1 5)
        refine ⟨2,?_⟩
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact h7
    · have h7 : m.val.val 7=3:=(congrArg m.val.val h3).symm.trans (m.val.property.1 3)
      generalize h5 : m.val.val 5 = j5
      fin_cases j5
      · exact ((by decide : (5:Fin 8) ≠ 2) (m.val.val.injective (h5.trans h2.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 4) (m.val.val.injective (h5.trans h4.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 0) (m.val.val.injective (h5.trans h0.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 7) (m.val.val.injective (h5.trans h7.symm))).elim
      · exact (m.property 5 (by rw [h5]; rfl)).elim
      · exact (m.property 5 (by rw [h5]; rfl)).elim
      · have h6 : m.val.val 6=5:=(congrArg m.val.val h5).symm.trans (m.val.property.1 5)
        refine ⟨3,?_⟩
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact h7
      · exact ((by decide : (5:Fin 8) ≠ 3) (m.val.val.injective (h5.trans h3.symm))).elim
  · have h5 : m.val.val 5=1:=(congrArg m.val.val h1).symm.trans (m.val.property.1 1)
    generalize h3 : m.val.val 3 = j3
    fin_cases j3
    · exact ((by decide : (3:Fin 8) ≠ 2) (m.val.val.injective (h3.trans h2.symm))).elim
    · exact ((by decide : (3:Fin 8) ≠ 5) (m.val.val.injective (h3.trans h5.symm))).elim
    · exact (m.property 3 (by rw [h3]; rfl)).elim
    · exact (m.property 3 (by rw [h3]; rfl)).elim
    · have h4 : m.val.val 4=3:=(congrArg m.val.val h3).symm.trans (m.val.property.1 3)
      generalize h6 : m.val.val 6 = j6
      fin_cases j6
      · exact ((by decide : (6:Fin 8) ≠ 2) (m.val.val.injective (h6.trans h2.symm))).elim
      · exact ((by decide : (6:Fin 8) ≠ 5) (m.val.val.injective (h6.trans h5.symm))).elim
      · exact ((by decide : (6:Fin 8) ≠ 0) (m.val.val.injective (h6.trans h0.symm))).elim
      · exact ((by decide : (6:Fin 8) ≠ 4) (m.val.val.injective (h6.trans h4.symm))).elim
      · exact ((by decide : (6:Fin 8) ≠ 3) (m.val.val.injective (h6.trans h3.symm))).elim
      · exact ((by decide : (6:Fin 8) ≠ 1) (m.val.val.injective (h6.trans h1.symm))).elim
      · exact (m.property 6 (by rw [h6]; rfl)).elim
      · exact (m.property 6 (by rw [h6]; rfl)).elim
    · exact ((by decide : (3:Fin 8) ≠ 1) (m.val.val.injective (h3.trans h1.symm))).elim
    · have h6 : m.val.val 6=3:=(congrArg m.val.val h3).symm.trans (m.val.property.1 3)
      generalize h4 : m.val.val 4 = j4
      fin_cases j4
      · exact ((by decide : (4:Fin 8) ≠ 2) (m.val.val.injective (h4.trans h2.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 5) (m.val.val.injective (h4.trans h5.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 0) (m.val.val.injective (h4.trans h0.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 6) (m.val.val.injective (h4.trans h6.symm))).elim
      · exact (m.property 4 (by rw [h4]; rfl)).elim
      · exact (m.property 4 (by rw [h4]; rfl)).elim
      · exact ((by decide : (4:Fin 8) ≠ 3) (m.val.val.injective (h4.trans h3.symm))).elim
      · have h7 : m.val.val 7=4:=(congrArg m.val.val h4).symm.trans (m.val.property.1 4)
        refine ⟨4,?_⟩
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact h7
    · have h7 : m.val.val 7=3:=(congrArg m.val.val h3).symm.trans (m.val.property.1 3)
      generalize h4 : m.val.val 4 = j4
      fin_cases j4
      · exact ((by decide : (4:Fin 8) ≠ 2) (m.val.val.injective (h4.trans h2.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 5) (m.val.val.injective (h4.trans h5.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 0) (m.val.val.injective (h4.trans h0.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 7) (m.val.val.injective (h4.trans h7.symm))).elim
      · exact (m.property 4 (by rw [h4]; rfl)).elim
      · exact (m.property 4 (by rw [h4]; rfl)).elim
      · have h6 : m.val.val 6=4:=(congrArg m.val.val h4).symm.trans (m.val.property.1 4)
        refine ⟨5,?_⟩
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact h7
      · exact ((by decide : (4:Fin 8) ≠ 3) (m.val.val.injective (h4.trans h3.symm))).elim
  · have h6 : m.val.val 6=1:=(congrArg m.val.val h1).symm.trans (m.val.property.1 1)
    generalize h3 : m.val.val 3 = j3
    fin_cases j3
    · exact ((by decide : (3:Fin 8) ≠ 2) (m.val.val.injective (h3.trans h2.symm))).elim
    · exact ((by decide : (3:Fin 8) ≠ 6) (m.val.val.injective (h3.trans h6.symm))).elim
    · exact (m.property 3 (by rw [h3]; rfl)).elim
    · exact (m.property 3 (by rw [h3]; rfl)).elim
    · have h4 : m.val.val 4=3:=(congrArg m.val.val h3).symm.trans (m.val.property.1 3)
      generalize h5 : m.val.val 5 = j5
      fin_cases j5
      · exact ((by decide : (5:Fin 8) ≠ 2) (m.val.val.injective (h5.trans h2.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 6) (m.val.val.injective (h5.trans h6.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 0) (m.val.val.injective (h5.trans h0.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 4) (m.val.val.injective (h5.trans h4.symm))).elim
      · exact (m.property 5 (by rw [h5]; rfl)).elim
      · exact (m.property 5 (by rw [h5]; rfl)).elim
      · exact ((by decide : (5:Fin 8) ≠ 1) (m.val.val.injective (h5.trans h1.symm))).elim
      · have h7 : m.val.val 7=5:=(congrArg m.val.val h5).symm.trans (m.val.property.1 5)
        refine ⟨6,?_⟩
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact h7
    · have h5 : m.val.val 5=3:=(congrArg m.val.val h3).symm.trans (m.val.property.1 3)
      generalize h4 : m.val.val 4 = j4
      fin_cases j4
      · exact ((by decide : (4:Fin 8) ≠ 2) (m.val.val.injective (h4.trans h2.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 6) (m.val.val.injective (h4.trans h6.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 0) (m.val.val.injective (h4.trans h0.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 5) (m.val.val.injective (h4.trans h5.symm))).elim
      · exact (m.property 4 (by rw [h4]; rfl)).elim
      · exact (m.property 4 (by rw [h4]; rfl)).elim
      · exact ((by decide : (4:Fin 8) ≠ 1) (m.val.val.injective (h4.trans h1.symm))).elim
      · have h7 : m.val.val 7=4:=(congrArg m.val.val h4).symm.trans (m.val.property.1 4)
        refine ⟨7,?_⟩
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact h7
    · exact ((by decide : (3:Fin 8) ≠ 1) (m.val.val.injective (h3.trans h1.symm))).elim
    · have h7 : m.val.val 7=3:=(congrArg m.val.val h3).symm.trans (m.val.property.1 3)
      generalize h4 : m.val.val 4 = j4
      fin_cases j4
      · exact ((by decide : (4:Fin 8) ≠ 2) (m.val.val.injective (h4.trans h2.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 6) (m.val.val.injective (h4.trans h6.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 0) (m.val.val.injective (h4.trans h0.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 7) (m.val.val.injective (h4.trans h7.symm))).elim
      · exact (m.property 4 (by rw [h4]; rfl)).elim
      · exact (m.property 4 (by rw [h4]; rfl)).elim
      · exact ((by decide : (4:Fin 8) ≠ 1) (m.val.val.injective (h4.trans h1.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 3) (m.val.val.injective (h4.trans h3.symm))).elim
  · have h7 : m.val.val 7=1:=(congrArg m.val.val h1).symm.trans (m.val.property.1 1)
    generalize h3 : m.val.val 3 = j3
    fin_cases j3
    · exact ((by decide : (3:Fin 8) ≠ 2) (m.val.val.injective (h3.trans h2.symm))).elim
    · exact ((by decide : (3:Fin 8) ≠ 7) (m.val.val.injective (h3.trans h7.symm))).elim
    · exact (m.property 3 (by rw [h3]; rfl)).elim
    · exact (m.property 3 (by rw [h3]; rfl)).elim
    · have h4 : m.val.val 4=3:=(congrArg m.val.val h3).symm.trans (m.val.property.1 3)
      generalize h5 : m.val.val 5 = j5
      fin_cases j5
      · exact ((by decide : (5:Fin 8) ≠ 2) (m.val.val.injective (h5.trans h2.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 7) (m.val.val.injective (h5.trans h7.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 0) (m.val.val.injective (h5.trans h0.symm))).elim
      · exact ((by decide : (5:Fin 8) ≠ 4) (m.val.val.injective (h5.trans h4.symm))).elim
      · exact (m.property 5 (by rw [h5]; rfl)).elim
      · exact (m.property 5 (by rw [h5]; rfl)).elim
      · have h6 : m.val.val 6=5:=(congrArg m.val.val h5).symm.trans (m.val.property.1 5)
        refine ⟨8,?_⟩
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact h7
      · exact ((by decide : (5:Fin 8) ≠ 1) (m.val.val.injective (h5.trans h1.symm))).elim
    · have h5 : m.val.val 5=3:=(congrArg m.val.val h3).symm.trans (m.val.property.1 3)
      generalize h4 : m.val.val 4 = j4
      fin_cases j4
      · exact ((by decide : (4:Fin 8) ≠ 2) (m.val.val.injective (h4.trans h2.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 7) (m.val.val.injective (h4.trans h7.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 0) (m.val.val.injective (h4.trans h0.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 5) (m.val.val.injective (h4.trans h5.symm))).elim
      · exact (m.property 4 (by rw [h4]; rfl)).elim
      · exact (m.property 4 (by rw [h4]; rfl)).elim
      · have h6 : m.val.val 6=4:=(congrArg m.val.val h4).symm.trans (m.val.property.1 4)
        refine ⟨9,?_⟩
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact h7
      · exact ((by decide : (4:Fin 8) ≠ 1) (m.val.val.injective (h4.trans h1.symm))).elim
    · have h6 : m.val.val 6=3:=(congrArg m.val.val h3).symm.trans (m.val.property.1 3)
      generalize h4 : m.val.val 4 = j4
      fin_cases j4
      · exact ((by decide : (4:Fin 8) ≠ 2) (m.val.val.injective (h4.trans h2.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 7) (m.val.val.injective (h4.trans h7.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 0) (m.val.val.injective (h4.trans h0.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 6) (m.val.val.injective (h4.trans h6.symm))).elim
      · exact (m.property 4 (by rw [h4]; rfl)).elim
      · exact (m.property 4 (by rw [h4]; rfl)).elim
      · exact ((by decide : (4:Fin 8) ≠ 3) (m.val.val.injective (h4.trans h3.symm))).elim
      · exact ((by decide : (4:Fin 8) ≠ 1) (m.val.val.injective (h4.trans h1.symm))).elim
    · exact ((by decide : (3:Fin 8) ≠ 1) (m.val.val.injective (h3.trans h1.symm))).elim

end AdS4CFT3.M2AllRankProtectedStressEightSlot
