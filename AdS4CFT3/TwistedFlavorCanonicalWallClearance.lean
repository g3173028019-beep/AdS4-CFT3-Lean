import AdS4CFT3.TwistedFlavorAggregateRadialRate
/-!
# A witness-free clearance observable on genuine Bethe vacua

The previous aggregate upper-rate criterion permits rowwise choices of
clearance. Here those choices are eliminated: a single number in (0,1]
is read directly from the roots in each row. Its threshold events are
precisely the existence of a distinct partner that is radially close and
simultaneously close to a chemical wall. Rank one has clearance one.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter Matrix Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology Matrix

def jointClear (p : Region) (s q : ℝ) : ℝ :=
  max |s| (min (b p-Real.sin q) (a p+Real.sin q))

theorem safe_iff_clear (p : Region) (δ s q : ℝ) : pairSafe p δ s q ↔ δ≤jointClear p s q := by
  simp [pairSafe,jointClear,le_max_iff,le_min_iff]

theorem jointClear_pos {p : Region} {q : ℝ} (ok : Independent.allowed p q) (s : ℝ) :
    0<jointClear p s q := by
  have h := sin_range ok
  exact (lt_min (sub_pos.mpr h.2) (by linarith [h.1])).trans_le (le_max_right ..)

def pairClear {N : ℕ} (p : Region) (w : Point N) (i j : Fin N) : ℝ :=
  if i=j then 1 else min 1 (jointClear p (rpart w j-rpart w i) (apart w i+apart w j))

def rowClear {N : ℕ} (p : Region) (w : Point N) (i : Fin N) : ℝ :=
  univ.inf' ⟨i,mem_univ _⟩ (pairClear p w i)

theorem rowClear_le_pair {N : ℕ} (p : Region) (w : Point N) (i j : Fin N) :
    rowClear p w i≤pairClear p w i j := inf'_le _ (mem_univ j)

theorem rowClear_le_one {N : ℕ} (p : Region) (w : Point N) (i : Fin N) :
    rowClear p w i≤1 := by simpa [pairClear] using rowClear_le_pair p w i i

theorem rowClear_pos {N : ℕ} {p : Region} {t η : ℝ} {w : Point N}
    (S : State p t η w) (i : Fin N) : 0<rowClear p w i := by
  have ne : (univ : Finset (Fin N)).Nonempty := ⟨i,mem_univ _⟩
  apply (Finset.lt_inf'_iff ne (f:=pairClear p w i)).mpr
  intro j _
  by_cases ij : i=j
  · simp [pairClear,ij]
  · simpa [pairClear,ij] using lt_min zero_lt_one (jointClear_pos (halfOk S i j) (rpart w j-rpart w i))

theorem rowClear_safe {N : ℕ} (p : Region) (w : Point N) {i j : Fin N} (ij : i≠j) :
    pairSafe p (rowClear p w i) (rpart w j-rpart w i) (apart w i+apart w j) := by
  apply (safe_iff_clear ..).mpr
  exact (rowClear_le_pair p w i j).trans (by simp [pairClear,ij])

theorem rowClear_optimal {N : ℕ} (p : Region) (w : Point N) (i : Fin N) {δ : ℝ} :
    δ≤rowClear p w i ↔ δ≤1 ∧
      ∀ j,i≠j → pairSafe p δ (rpart w j-rpart w i) (apart w i+apart w j) := by
  constructor
  · intro lower
    refine ⟨lower.trans (rowClear_le_one ..),?_⟩
    intro j ij
    exact (safe_iff_clear ..).mpr (lower.trans ((safe_iff_clear ..).mp (rowClear_safe p w ij)))
  · rintro ⟨cap,e⟩
    have ne : (univ : Finset (Fin N)).Nonempty := ⟨i,mem_univ _⟩
    apply (Finset.le_inf'_iff ne (pairClear p w i)).mpr
    intro j _
    by_cases ij : i=j
    · simpa [pairClear,ij] using cap
    · simpa [pairClear,ij] using le_min cap ((safe_iff_clear ..).mp (e j ij))

/-- This is an exact finite-rank test, including the border convention
(strictly below rather than at the threshold) and removing the diagonal. -/
theorem close_partner_iff {N : ℕ} (p : Region) (w : Point N) (i : Fin N) {ε : ℝ} (cap : ε≤1) :
    rowClear p w i<ε ↔ ∃ j,i≠j ∧ |rpart w j-rpart w i|<ε ∧
      (b p-Real.sin (apart w i+apart w j)<ε ∨ a p+Real.sin (apart w i+apart w j)<ε) := by
  rw [lt_iff_not_ge,rowClear_optimal]
  simp only [cap,true_and,not_forall]
  constructor
  · rintro ⟨j,ij,no⟩
    have split := not_or.mp no
    exact ⟨j,ij,lt_of_not_ge split.1,(not_and_or.mp split.2).imp lt_of_not_ge lt_of_not_ge⟩
  · rintro ⟨j,ij,rad,wall⟩
    refine ⟨j,ij,fun e=>?_⟩
    rcases e with d|⟨d₁,d₂⟩
    · exact (not_lt.mpr d) rad
    · exact wall.elim (not_lt.mpr d₁) (not_lt.mpr d₂)

theorem genuine_canonical_rates {k : ℕ} (hk : 0<k) {p : Region} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hη : Independent.allowed p η)
    (w : (N:ℕ)→Point N) (S : ∀ n,State p (levelTime k hk) η (w n))
    (avg : Tendsto (fun n : ℕ => (∑ i,Real.log (1+(rowClear p (w n) i)⁻¹))/sizeScale n)
      atTop (𝓝 0)) :
    (Tendsto (fun n => Real.log (radialSchur (k:ℝ) (fun i j=>coeff p (dif (w n) i j))).det/
      sizeScale n) atTop (𝓝 0)) ∧
    Tendsto (fun n => Real.log (poleRemovedJacobian (k:ℝ) (fun i j=>coeff p (dif (w n) i j)))/
      sizeScale n) atTop (𝓝 0) := by
  let δ := fun n=>rowClear p (w n)
  have pos : ∀ᶠ n : ℕ in atTop,∀ i,0<δ n i := Eventually.of_forall (fun n=>rowClear_pos (S n))
  have ok : ∀ᶠ n : ℕ in atTop,∀ i j : Fin n,i≠j →
      pairSafe p (δ n i) (rpart (w n) j-rpart (w n) i) (apart (w n) i+apart (w n) j) :=
    Eventually.of_forall (fun n _ _ ij=>rowClear_safe p (w n) ij)
  exact ⟨genuine_aggregate_radial_rate hk ha hb hη w S δ pos ok avg,
    genuine_aggregate_jacobian_rate hk ha hb hη w S δ pos ok avg⟩

#print axioms close_partner_iff
#print axioms genuine_canonical_rates
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
