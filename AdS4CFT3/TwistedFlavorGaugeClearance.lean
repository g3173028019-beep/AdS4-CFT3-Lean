import AdS4CFT3.TwistedFlavorVectorChargeSpacing
/-!
# Uniform Weyl clearance of the genuine charged saddles

The discrete logarithmic charge equation supplies a different mechanism
from the exclusion of joint chiral poles: if two same-node eigenvalues
are close, then their own angles are both interior, giving an all-partner
Lipschitz estimate. Combining the two mechanisms rules out exponentially
small same-node holonomy separations, with no lower radial gap as input.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def probeSlopeBudget (p : Region) : ℝ := jointScoreConst p*(1+4/cosFloor p)
def weylScale (k : ℕ) (p : Region) : ℝ :=
  min (1/4) (2*Real.pi/((k:ℝ)+probeSlopeBudget p))

theorem probe_budget {p : Region} (ha : 0<p.α) (hb : 0<p.β) {δ : ℝ} (dp : 0<δ) (d1 : δ≤1) :
    δ*interiorSlope p δ≤probeSlopeBudget p := by
  have g := floor_positive p ha hb
  have s : δ*interiorSlope p δ=jointScoreConst p*(δ+4/cosFloor p) := by
    unfold interiorSlope;field_simp
  rw [s,probeSlopeBudget]
  exact mul_le_mul_of_nonneg_left (add_le_add d1 le_rfl) (jointScoreConst_pos p).le

theorem weylScale_pos {p : Region} {k : ℕ} (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) :
    0<weylScale k p := by
  have g := floor_positive p ha hb
  have c := jointScoreConst_pos p
  unfold weylScale probeSlopeBudget
  exact lt_min (by norm_num) (by positivity)

theorem finite_weyl_clearance {p : Region} {N k : ℕ} {w : Point N} {η δ : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (S : State p (levelTime k hk) η w)
    (dp : 0<δ) (d1 : δ≤1) {i j : Fin N} (ij : i<j) (clear : δ≤rowClear p w i) :
    weylScale k p*δ/((N:ℝ)+1)≤colorDistance w i j := by
  have np := Nat.cast_nonneg N (α:=ℝ)
  have n1 : 0<(N:ℝ)+1 := by positivity
  have gd := floor_positive p ha hb
  have c := jointScoreConst_pos p
  have bp : 0<probeSlopeBudget p := by unfold probeSlopeBudget;positivity
  have kr : 0<(k:ℝ) := by exact_mod_cast hk
  have dk := add_pos kr bp
  have sp : 0 < interiorSlope p δ := by unfold interiorSlope;positivity
  have den : 0<(k:ℝ)+(N:ℝ)*interiorSlope p δ := by positivity
  have wp := weylScale_pos ha hb hk
  have b := probe_budget ha hb dp d1
  have u : δ*((k:ℝ)+(N:ℝ)*interiorSlope p δ)≤((N:ℝ)+1)*((k:ℝ)+probeSlopeBudget p) := by
    have h := mul_le_mul_of_nonneg_left b np
    nlinarith only [h,mul_le_mul_of_nonneg_right d1 kr.le,mul_nonneg np kr.le,bp.le]
  have label : 1≤(j:ℝ)-(i:ℝ) := by
    have z : i.val+1≤j.val := ij
    have q : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast z
    linarith only [q]
  apply le_trans _ (actual_vector_spacing ha hb hk S dp ij clear)
  apply le_min
  · apply (div_le_iff₀ n1).mpr
    have s := mul_le_mul_of_nonneg_right (min_le_left (1/4:ℝ) (2*Real.pi/((k:ℝ)+probeSlopeBudget p))) dp.le
    change weylScale k p*δ≤δ/4*((N:ℝ)+1)
    change weylScale k p*δ≤_ at s
    nlinarith only [s,mul_nonneg dp.le np]
  · apply (div_le_div_iff₀ n1 den).mpr
    have scaled := mul_le_mul_of_nonneg_left u wp.le
    have cst := (le_div_iff₀ dk).mp (min_le_right (1/4:ℝ) (2*Real.pi/((k:ℝ)+probeSlopeBudget p)))
    change weylScale k p*_≤_ at cst
    have t := mul_le_mul_of_nonneg_left cst n1.le
    have endp := mul_le_mul_of_nonneg_left label (show 0≤((N:ℝ)+1)*(2*Real.pi) by positivity)
    nlinarith only [scaled,t,endp]

theorem genuine_weyl_clearance {p : Region} {k : ℕ} (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) :
    ∃ L A : ℝ,0<L ∧ L≤1 ∧ 1≤A ∧ ∀ {N:ℕ} {w:Point N} {η:ℝ},0<N →
      State p (levelTime k hk) η w → ∀ i j,i≠j →
        weylScale k p*excludedScale N L A/((N:ℝ)+1)≤colorDistance w i j := by
  obtain ⟨L,A,Lp,L1,A1,lower⟩ := genuine_joint_clearance_bound ha hb hk
  refine ⟨L,A,Lp,L1,A1,?_⟩
  intro N w η hn S i j ij
  have n1 : 1≤(N:ℝ) := by exact_mod_cast hn
  have pow1 := one_le_pow₀ (n:=rounds N) (one_le_mul_of_one_le_of_one_le A1 n1)
  have pp := zero_lt_one.trans_le pow1
  have cp : 0<excludedScale N L A := div_pos Lp pp
  have c1 : excludedScale N L A≤1 := (div_le_one pp).mpr (L1.trans pow1)
  rcases lt_or_gt_of_ne ij with h|h
  · exact finite_weyl_clearance ha hb hk S cp c1 h (lower hn S i)
  · have m := finite_weyl_clearance ha hb hk S cp c1 h (lower hn S j)
    simpa only [colorDistance,abs_sub_comm (rpart w j) (rpart w i),abs_sub_comm (apart w j) (apart w i)] using m

#print axioms genuine_weyl_clearance
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
