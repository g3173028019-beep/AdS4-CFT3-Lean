import AdS4CFT3.D4CollectiveAnalytic

/-! # Fiberwise reconstruction, not an ambient six-spinor count

A vector killed by the hyperplane normal is determined by its three
non-pivot entries. A skew bivector killed by that same normal is
determined by its three complementary Plücker entries. The inverse map
uses the genuine wedge of vectors in the moving hyperplane. Thus the
analytic kernel used for the collective level-one count is exactly the
subbundle built from D4 Goldstini, including at coordinate walls when
a different pivot is chosen. No global frame is needed. -/

noncomputable section
namespace AdS4CFT3.D4CollectiveFibers
open D4CollectiveAnalytic (iota pairing)
open D4GoldstinoBundle (Four skip frame lp wedge)
open D4GoldstinoKoszul (skew pull)

/-- Lift internal three-component data into the fixed ambient field. -/
def liftVec (f : Four) (p : Fin 4) (u : Fin 3 → ℂ) : Four :=
  fun i => ∑ a, u a * frame f p a i

def coordinates (p : Fin 4) (x : Four) : Fin 3 → ℂ := fun a => x (skip p a)

theorem coordinates_lift (f : Four) (p : Fin 4) (u : Fin 3 → ℂ) :
    coordinates p (liftVec f p u) = u := by
  funext a
  change (∑ b, u b * frame f p b (skip p a)) = u a
  simp [D4GoldstinoBundle.plane_coords, mul_ite]

theorem normal_lift (f : Four) (p : Fin 4) (hp : f p ≠ 0) (u : Fin 3 → ℂ) :
    pairing f (liftVec f p u) = 0 := by
  change (∑ i, f i * ∑ a, u a * frame f p a i) = 0
  calc
    _ = ∑ a, ∑ i, u a * (f i * frame f p a i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _; ring
    _ = ∑ a, u a * lp f (frame f p a) := by simp only [lp, Finset.mul_sum]
    _ = 0 := by simp [D4GoldstinoBundle.ker_frame _ _ hp]

theorem normal_unique (f : Four) (p : Fin 4) (hp : f p ≠ 0) {u v : Four}
    (hu : pairing f u = 0) (hv : pairing f v = 0)
    (off : coordinates p u = coordinates p v) : u = v := by
  have hother (i : Fin 4) (hi : i ≠ p) : u i = v i := by
    obtain ⟨a, rfl⟩ := D4GoldstinoBundle.skips.2.2 p i hi.symm
    exact congrFun off a
  have all : (∑ i, f i * (u i - v i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hu.trans hv.symm)
  rw [Finset.sum_eq_single p] at all
  · funext i; by_cases H : i = p
    · subst i; exact sub_eq_zero.mp ((mul_eq_zero.mp all).resolve_left hp)
    · exact hother i H
  · intro i _ hi; simp [hother i hi]
  · simp

theorem lift_coordinates (f : Four) (p : Fin 4) (hp : f p ≠ 0) (u : Four)
    (h : pairing f u = 0) : liftVec f p (coordinates p u) = u :=
  normal_unique f p hp (normal_lift f p hp _) h (coordinates_lift _ _ _)

theorem skew_diagonal (a : Fin 6 → ℂ) (i : Fin 4) : skew a i i = 0 := by
  fin_cases i <;> rfl

theorem left_normal (f : Four) (b : Fin 6 → ℂ) (j : Fin 4) :
    pairing f (fun i => skew b i j) = iota f b j := rfl

theorem right_normal (f : Four) (b : Fin 6 → ℂ) (i : Fin 4) :
    pairing f (skew b i) = -iota f b i := by
  change (∑ j, f j * skew b i j) = -(∑ j, f j * skew b j i)
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [D4GoldstinoKoszul.skew_alt b i j, mul_neg]

/-- Uniqueness of a horizontal ambient bivector from its internal matrix. -/
theorem unique_biv (f : Four) (p : Fin 4) (hp : f p ≠ 0) {u v : Fin 6 → ℂ}
    (hu : ∀ j, iota f u j = 0) (hv : ∀ j, iota f v j = 0)
    (off : ∀ a b, skew u (skip p a) (skip p b) = skew v (skip p a) (skip p b)) :
    u = v := by
  have row (a : Fin 3) : skew u (skip p a) = skew v (skip p a) := by
    apply normal_unique f p hp
    · rw [right_normal, hu, neg_zero]
    · rw [right_normal, hv, neg_zero]
    · exact funext (off a)
  have col (j : Fin 4) : (fun i => skew u i j) = fun i => skew v i j := by
    apply normal_unique f p hp (hu j) (hv j)
    exact funext fun a => congrFun (row a) j
  have h : skew u = skew v := funext fun i => funext fun j => congrFun (col j) i
  simpa only [D4GoldstinoKoszul.pull_skew] using congrArg pull h

/-- Coefficients correspond to the cyclic basis (12,20,01), with labels
starting at 0 in the three-dimensional moving frame. -/
def coefficients (p : Fin 4) (u : Fin 6 → ℂ) : Fin 3 → ℂ :=
  fun a => skew u (skip p (a+1)) (skip p (a+2))

def oriented (c : Fin 3 → ℂ) : Fin 3 → Fin 3 → ℂ :=
  ![![0,c 2,-c 1],![-c 2,0,c 0],![c 1,-c 0,0]]

theorem coeff_matrix (p : Fin 4) (u : Fin 6 → ℂ) (a b : Fin 3) :
    skew u (skip p a) (skip p b) = oriented (coefficients p u) a b := by
  fin_cases a <;> fin_cases b
  all_goals first
    | exact skew_diagonal _ _
    | rfl
    | exact D4GoldstinoKoszul.skew_alt _ _ _

def productTerm (f : Four) (p : Fin 4) (c : Fin 3 → ℂ) (i j : Fin 4) : ℂ :=
  ∑ a : Fin 3, c a * (frame f p (a+1) i * frame f p (a+2) j)

def liftBiv (f : Four) (p : Fin 4) (c : Fin 3 → ℂ) : Fin 6 → ℂ :=
  pull fun i j => productTerm f p c i j - productTerm f p c j i

theorem pluecker (f : Four) (p : Fin 4) (c : Fin 3 → ℂ) (i j : Fin 4) :
    skew (liftBiv f p c) i j =
      ∑ a : Fin 3, c a * wedge (frame f p (a+1)) (frame f p (a+2)) i j := by
  rw [liftBiv, D4GoldstinoKoszul.skew_diff]
  simp only [productTerm, wedge, mul_sub, Finset.sum_sub_distrib]

theorem coefficients_lift (f : Four) (p : Fin 4) (c : Fin 3 → ℂ) :
    coefficients p (liftBiv f p c) = c := by
  funext b
  change skew (liftBiv f p c) (skip p (b+1)) (skip p (b+2)) = c b
  rw [pluecker]
  fin_cases b <;> simp [Fin.sum_univ_three, wedge, D4GoldstinoBundle.plane_coords]

theorem horizontal_lift (f : Four) (p : Fin 4) (hp : f p ≠ 0) (c : Fin 3 → ℂ)
    (j : Fin 4) : iota f (liftBiv f p c) j = 0 := by
  simp only [iota, pluecker, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  have h := congrFun (D4GoldstinoBundle.contract_wedge f
    (frame f p (a+1)) (frame f p (a+2))) j
  simp only [D4GoldstinoBundle.ker_frame _ _ hp, zero_smul, sub_zero, Pi.zero_apply] at h
  calc
    _ = c a * (∑ i, f i * wedge (frame f p (a+1)) (frame f p (a+2)) i j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ = 0 := by
      change c a * D4GoldstinoBundle.contraction f
        (wedge (frame f p (a+1)) (frame f p (a+2))) j = 0
      rw [h, mul_zero]

theorem lift_coefficients (f : Four) (p : Fin 4) (hp : f p ≠ 0) (a : Fin 6 → ℂ)
    (h : ∀ j, iota f a j = 0) : liftBiv f p (coefficients p a) = a := by
  apply unique_biv f p hp (horizontal_lift f p hp _) h
  intro x y
  rw [coeff_matrix, coefficients_lift, ← coeff_matrix]

/-- An actual inverse for the moving fiber, not the existence of an
abstract three-dimensional space with the same dimensions. -/
def patch (f : Four) (p : Fin 4) (hp : f p ≠ 0) :
    (Fin 3 → ℂ) ≃ {b : Fin 6 → ℂ // ∀ j, iota f b j = 0} where
  toFun c := ⟨liftBiv f p c, horizontal_lift f p hp c⟩
  invFun b := coefficients p b.1
  left_inv := coefficients_lift f p
  right_inv b := Subtype.ext (lift_coefficients f p hp _ b.2)

/-- Change of local coefficients preserves the ambient bivector without
a gauge choice; this also proves cocycle consistency on triple overlaps. -/
def rechart (f : Four) (p q : Fin 4) (c : Fin 3 → ℂ) : Fin 3 → ℂ :=
  coefficients q (liftBiv f p c)

theorem rechart_sound (f : Four) (p q : Fin 4) (hp : f p ≠ 0) (hq : f q ≠ 0)
    (c : Fin 3 → ℂ) : liftBiv f q (rechart f p q c) = liftBiv f p c :=
  lift_coefficients f q hq _ (horizontal_lift f p hp _)

theorem rechart_cocycle (f : Four) (p q r : Fin 4) (hp : f p ≠ 0)
    (hq : f q ≠ 0) (c : Fin 3 → ℂ) :
    rechart f q r (rechart f p q c) = rechart f p r c :=
  congrArg (coefficients r) (rechart_sound f p q hp hq c)

/-- Precisely the condition used in the holomorphic one-Goldstino rank
theorem: at every point there is one and only one internal coefficient
triple in each nonsingular chart. -/
theorem global_membership (d : ℤ) (g : Fin 6 → D4GoldstinoLevels.sections d) :
    g ∈ D4CollectiveAnalytic.BivectorSections d ↔
      ∀ (x : DibaryonSections.NZ) p, x.1 p ≠ 0 →
        ∃! c : Fin 3 → ℂ, liftBiv x.1 p c = fun i => (g i).1 x := by
  constructor
  · intro h x p hp
    let a : Fin 6 → ℂ := fun i => (g i).1 x
    refine ⟨coefficients p a, lift_coefficients _ _ hp _ (h x), ?_⟩
    intro c hc
    exact (coefficients_lift x.1 p c).symm.trans (congrArg (coefficients p) hc)
  · intro h x j
    have hne : ∃ p, x.1 p ≠ 0 := by
      by_contra! hh
      exact x.2 (funext hh)
    obtain ⟨p, hp⟩ := hne
    obtain ⟨c, hc, _⟩ := h x p hp
    rw [← hc]
    exact horizontal_lift _ _ hp _ j

end AdS4CFT3.D4CollectiveFibers
#print axioms AdS4CFT3.D4CollectiveFibers.global_membership
#print axioms AdS4CFT3.D4CollectiveFibers.rechart_cocycle
