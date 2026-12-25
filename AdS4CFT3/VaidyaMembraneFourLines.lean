import AdS4CFT3.VaidyaMembraneStripWitnesses

/-!
# Noncrossing four-line membrane competition for two equal strips

Compare adjacent and nested endpoint pairings in the homogeneous
two-strip quench. We impose separation while all components exist;
nested caps also cannot outlive the outer cap in the past. The simultaneous
upper witnesses satisfy these conditions. Thus the answer comes from
an actual minimum of physically compatible worldlines, rather than
illegitimately treating intersecting minimizers as independent choices.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.VaidyaMembrane

private theorem half_nonneg {x : ℝ} (P : 0 ≤ x) : 0 ≤ x/2 := div_nonneg P (by norm_num)

structure AdjacentPairs (T W g : ℝ) where
  left : PairWitness T (W/2)
  right : PairWitness T (W/2)
  apart : ∀t∈Icc left.start T,t∈Icc right.start T → left.right t ≤ W+g+right.left t

structure NestedPairs (T W g : ℝ) where
  outer : PairWitness T (W+g/2)
  inner : PairWitness T (g/2)
  life : outer.start ≤ inner.start
  encloses : ∀t∈Icc outer.start T,t∈Icc inner.start T → outer.left t ≤ inner.left t ∧ inner.right t ≤ outer.right t

def fourLineValues (T W g : ℝ) :=
  {c:ℝ | (∃P : AdjacentPairs T W g,c=P.left.cost+P.right.cost) ∨
    (∃P : NestedPairs T W g,c=P.outer.cost+P.inner.cost)}
def combinedValue (T W g : ℝ) := min (2*stripValue T (W/2)) (stripValue T (W+g/2)+stripValue T (g/2))

theorem winner_nested_lifetimes {T r R : ℝ} (H : 0 ≤ T) (P : 0 ≤ r) (B : r ≤ R) :
    (winner H (P.trans B)).start ≤ (winner H P).start := by
  by_cases L : T*entanglementSpeed ≤ R
  · have I := ((winner H P).start_in_slab H).1
    simpa only [winner,dif_pos L,PairWitness.start] using I
  · have K : ¬T*entanglementSpeed ≤ r := fun e=>L (e.trans B)
    simp only [winner,dif_neg L,dif_neg K,PairWitness.start,butterflyPair,coneStart]
    exact sub_le_sub_left (div_le_div_of_nonneg_right B neutral_shock_speed.2.2.le) T

def adjacentWinners {T W g : ℝ} (H : 0 ≤ T) (P : 0 ≤ W) (G : 0 ≤ g) : AdjacentPairs T W g where
  left := winner H (half_nonneg P)
  right := winner H (half_nonneg P)
  apart := by
    intro t S Z
    rw [(active_winner_positions H (half_nonneg P) S).2,(active_winner_positions H (half_nonneg P) Z).1]
    have k := (support_inside (half_nonneg P) S.2).2; linarith only [k,G]

def nestedWinners {T W g : ℝ} (H : 0 ≤ T) (P : 0 ≤ W) (G : 0 ≤ g) : NestedPairs T W g where
  outer := winner H (add_nonneg P (half_nonneg G))
  inner := winner H (half_nonneg G)
  life := winner_nested_lifetimes H (half_nonneg G) (le_add_of_nonneg_left P)
  encloses := by
    intro t L S
    have e := active_winner_positions H (add_nonneg P (half_nonneg G)) L
    have f := active_winner_positions H (half_nonneg G) S
    have n := nested_support (half_nonneg G) (le_add_of_nonneg_left P) S.2
    rw [e.1,e.2,f.1,f.2]; exact ⟨neg_le_neg n,n⟩

theorem four_line_global_minimum {T W g : ℝ} (H : 0 ≤ T) (P : 0 ≤ W) (G : 0 ≤ g) :
    IsLeast (fourLineValues T W g) (combinedValue T W g) := by
  constructor
  · by_cases E : 2*stripValue T (W/2) ≤ stripValue T (W+g/2)+stripValue T (g/2)
    · rw [combinedValue,min_eq_left E]
      refine Or.inl ⟨adjacentWinners H P G,?_⟩
      simp only [adjacentWinners,winner_cost]; ring
    · rw [combinedValue,min_eq_right (le_of_not_ge E)]
      refine Or.inr ⟨nestedWinners H P G,?_⟩; simp only [nestedWinners,winner_cost]
  · rintro _ (⟨A,rfl⟩|⟨B,rfl⟩)
    · have K := (strip_global_minimum H (half_nonneg P)).2
      have F := K A.left.cost_in_spectrum; have R := K A.right.cost_in_spectrum
      exact (min_le_left _ _).trans (by linarith only [F,R])
    · have L := (strip_global_minimum H (add_nonneg P (half_nonneg G))).2 B.outer.cost_in_spectrum
      have S := (strip_global_minimum H (half_nonneg G)).2 B.inner.cost_in_spectrum
      exact (min_le_right _ _).trans (add_le_add L S)

#print axioms four_line_global_minimum
end AdS4CFT3.VaidyaMembrane
