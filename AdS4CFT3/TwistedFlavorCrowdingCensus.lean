import AdS4CFT3.TwistedFlavorCanonicalWallClearance
import AdS4CFT3.TwistedRadialMarkedNeighbors
/-!
# Counting genuine near-wall collision rows with two ordered scans

At each angular wall keep only the sites within a prescribed *single-site*
distance. Test consecutive pairs in that marked list at radial precision ε.
The number of actual unsafe rows lies between marked-bond counts from
thin windows and twice the summed counts from enlarged windows. Constants
depend only on the physical chemical region, not on rank. Sites can
accumulate on opposite walls without making a bad pair.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.MarkedNeighbors

def wallDepth {N : ℕ} (p : Region) (w : Point N) (upperSide : Bool) (i : Fin N) : ℝ :=
  if upperSide then upper p/2-apart w i else apart w i-lower p/2

def wallSites {N : ℕ} (p : Region) (w : Point N) (upperSide : Bool) (τ : ℝ) : Finset (Fin N) :=
  univ.filter (fun i=>wallDepth p w upperSide i<τ)

def dangerRows {N : ℕ} (p : Region) (w : Point N) (ε : ℝ) : Finset (Fin N) :=
  univ.filter (fun i=>rowClear p w i<ε)

def shortCount {N : ℕ} (p : Region) (w : Point N) (upperSide : Bool) (τ ε : ℝ) : ℕ :=
  (shortBonds (wallSites p w upperSide τ) (rpart w) ε).card

theorem depth_pos {N : ℕ} {p : Region} {w : Point N} {t η : ℝ}
    (S : State p t η w) (i : Fin N) (side : Bool) : 0<wallDepth p w side i := by
  have h := Baryonic.angles S i
  cases side <;> simp [wallDepth] <;> linarith [h.1,h.2]

theorem upper_pair_depth_cost {N : ℕ} {p : Region} {w : Point N} {t η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) (i j : Fin N) :
    cosFloor p*(wallDepth p w true i+wallDepth p w true j) ≤ b p-Real.sin (apart w i+apart w j) ∧
    b p-Real.sin (apart w i+apart w j) ≤ wallDepth p w true i+wallDepth p w true j := by
  have A := sine_gaps p ha hb (halfOk S i j)
  simpa only [wallDepth,if_true,show upper p/2-apart w i+(upper p/2-apart w j)=
    upper p-(apart w i+apart w j) by ring] using And.intro A.1 A.2.1

theorem lower_pair_depth_cost {N : ℕ} {p : Region} {w : Point N} {t η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) (i j : Fin N) :
    cosFloor p*(wallDepth p w false i+wallDepth p w false j) ≤ a p+Real.sin (apart w i+apart w j) ∧
    a p+Real.sin (apart w i+apart w j) ≤ wallDepth p w false i+wallDepth p w false j := by
  have A := sine_gaps p ha hb (halfOk S i j)
  simpa only [wallDepth,Bool.false_eq_true,if_false,show apart w i-lower p/2+(apart w j-lower p/2)=
    (apart w i+apart w j)-lower p by ring] using A.2.2

theorem depth_band {γ a b ε : ℝ} (g0 : 0<γ) (a0 : 0≤a) (b0 : 0≤b)
    (h : γ*(a+b)<ε) : a<ε/γ ∧ b<ε/γ := by
  constructor <;> apply (lt_div_iff₀ g0).mpr
  · nlinarith only [h,mul_nonneg g0.le b0]
  · nlinarith only [h,mul_nonneg g0.le a0]

theorem unsafe_rows_in_marked_cloud {N : ℕ} {p : Region} {w : Point N} {t η ε : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) (cap : ε≤1) :
    dangerRows p w ε ⊆ nearSites (wallSites p w true (ε/cosFloor p)) (rpart w) ε ∪
      nearSites (wallSites p w false (ε/cosFloor p)) (rpart w) ε := by
  intro i hi
  have h := (mem_filter.mp hi).2
  obtain ⟨j,ij,dist,ob⟩ := (close_partner_iff p w i cap).mp h
  have pair (side : Bool) (z : cosFloor p*(wallDepth p w side i+wallDepth p w side j)<ε) :
      i∈nearSites (wallSites p w side (ε/cosFloor p)) (rpart w) ε := by
    have margin := depth_band (floor_positive p ha hb) (depth_pos S i side).le (depth_pos S j side).le z
    exact mem_near.mpr ⟨mem_filter.mpr ⟨mem_univ _,margin.1⟩,j,
      mem_filter.mpr ⟨mem_univ _,margin.2⟩,ij,dist⟩
  rcases ob with up|lo
  · exact mem_union_left _ (pair true ((upper_pair_depth_cost ha hb S i j).1.trans_lt up))
  · exact mem_union_right _ (pair false ((lower_pair_depth_cost ha hb S i j).1.trans_lt lo))

theorem marked_thin_implies_unsafe {N : ℕ} {p : Region} {w : Point N} {t η ε : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) (cap : ε≤1) (side : Bool) :
    nearSites (wallSites p w side (ε/2)) (rpart w) ε ⊆ dangerRows p w ε := by
  intro i hi
  obtain ⟨memi,j,memj,ij,dist⟩ := mem_near.mp hi
  have di := (mem_filter.mp memi).2
  have dj := (mem_filter.mp memj).2
  have total : wallDepth p w side i+wallDepth p w side j<ε := by linarith
  apply mem_filter.mpr
  refine ⟨mem_univ _,(close_partner_iff p w i cap).mpr ⟨j,ij,dist,?_⟩⟩
  cases side
  · exact Or.inr ((lower_pair_depth_cost ha hb S i j).2.trans_lt total)
  · exact Or.inl ((upper_pair_depth_cost ha hb S i j).2.trans_lt total)

/-- Both tests involve neighbor bonds only in radially ordered marked
lists, not an O(N²) list of potentially unsafe pairs. The thick-window
bound counts both endpoints, which accounts for the factor two. -/
theorem genuine_crowding_census {N k : ℕ} {p : Region} {w : Point N} {η ε : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (S : State p (levelTime k hk) η w) (cap : ε≤1) :
    (∀ side,shortCount p w side (ε/2) ε ≤ (dangerRows p w ε).card) ∧
    (dangerRows p w ε).card ≤ 2*(shortCount p w true (ε/cosFloor p) ε+
      shortCount p w false (ε/cosFloor p) ε) := by
  have order := (strict_order hk S).antitone
  constructor
  · intro side
    exact (near_card_lower order ε).trans (card_le_card (marked_thin_implies_unsafe ha hb S cap side))
  · have inc := card_le_card (unsafe_rows_in_marked_cloud ha hb S cap)
    rw [Nat.mul_add]
    exact (inc.trans (card_union_le _ _)).trans
      (add_le_add (near_card_upper order ε) (near_card_upper order ε))

#print axioms genuine_crowding_census
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
