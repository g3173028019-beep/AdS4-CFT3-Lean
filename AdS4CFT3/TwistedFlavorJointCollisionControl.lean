import AdS4CFT3.TwistedFlavorRadialDeterminantCriterion
import AdS4CFT3.TwistedRadialHadamardCap
/-!
# Resolving a collision by either its radius or its angle

The full hyperbolic score becomes large only where radial coincidence
and an angular wall occur together. An interior pair is harmless even
at zero radial separation. Each site may choose its own regulator and
each incident edge may use a different branch of this alternative.
Self-poles are never tested against that regulator.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Matrix Finset Complex Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning
open scoped Matrix

def pairSafe (p : Region) (δ s q : ℝ) : Prop :=
  δ≤|s| ∨ (δ≤b p-Real.sin q ∧ δ≤a p+Real.sin q)

def jointScoreConst (p : Region) : ℝ := max (4/cosFloor p) (2*Real.cosh 1)

theorem jointScoreConst_pos (p : Region) : 0<jointScoreConst p :=
  (mul_pos (by norm_num) (Real.cosh_pos _)).trans_le (le_max_right ..)

/-- In the small radial ball the norm of the numerator is uniformly
bounded and the pole denominator has a floor in the sine variable.
There is no singularity at s=0 for a wall-clear pair. -/
theorem channel_by_sine_gap {δ s q c : ℝ} (hd : 0<δ) (hs : |s|≤1)
    (hc : |c|≤1) (gap : δ≤|c-Real.sin q|) :
    ‖AdS4CFT3.Twisted.KernelClearance.channel c s q‖ ≤ Real.cosh 1/δ := by
  let z := AdS4CFT3.Twisted.KernelClearance.point s q
  have den : δ≤‖pole c (sa s q)‖ := gap.trans (poleGap c s q hc)
  have num : ‖Complex.cosh z‖≤Real.cosh 1 :=
    (AdS4CFT3.Twisted.KernelClearance.numerator_cap s q).trans
      (Real.cosh_le_cosh.mpr (by simpa using hs))
  change ‖Complex.cosh z / pole c (sa s q)‖ ≤ _
  rw [norm_div]
  exact div_le_div₀ (Real.cosh_pos _).le num hd den

theorem score_by_joint_clearance {p : Region} (ha : 0<p.α) (hb : 0<p.β)
    {δ s q : ℝ} (hd : 0<δ) (qWindow : Independent.allowed p q) (ok : pairSafe p δ s q) :
    ‖AdS4CFT3.Twisted.KernelClearance.score (a p) (b p) s q‖ ≤ jointScoreConst p*(1+δ⁻¹) := by
  have γ := floor_positive p ha hb
  have c := floor_bound p ha hb ⟨qWindow.1.le,qWindow.2.le⟩
  have F : 0≤1+δ⁻¹ := by positivity
  have K := jointScoreConst_pos p
  rcases ok with spaced|gaps
  · have cap := AdS4CFT3.Twisted.KernelClearance.score_separated hd spaced γ c (a p) (b p)
    have mono : 2/cosFloor p ≤ jointScoreConst p :=
      (div_le_div_of_nonneg_right (by norm_num : (2:ℝ)≤4) γ.le).trans (le_max_left ..)
    exact cap.trans (by
      calc
        _ = 2/cosFloor p*(1+δ⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right mono F)
  · by_cases far : 1≤|s|
    · have cap := AdS4CFT3.Twisted.KernelClearance.score_separated zero_lt_one far γ c (a p) (b p)
      have f : 1≤1+δ⁻¹ := by linarith [inv_nonneg.mpr hd.le]
      have bound : ‖AdS4CFT3.Twisted.KernelClearance.score (a p) (b p) s q‖ ≤ 4/cosFloor p := by
        norm_num at cap
        exact cap
      have upper : 4/cosFloor p≤jointScoreConst p := le_max_left _ _
      exact bound.trans (upper.trans (by simpa using mul_le_mul_of_nonneg_left f K.le))
    · have sr := sin_range qWindow
      have lo : 0<a p+Real.sin q := by linarith [sr.1]
      have hi : 0<b p-Real.sin q := by linarith [sr.2]
      have E := channel_by_sine_gap (s:=s) (q:=q) hd (le_of_not_ge far) (abs_b_le p)
        (by simpa [abs_of_pos hi] using gaps.1)
      have negGap : abs (-a p-Real.sin q)=a p+Real.sin q := by
        rw [show -a p-Real.sin q = -(a p+Real.sin q) by ring,abs_neg,abs_of_pos lo]
      have L := channel_by_sine_gap (s:=s) (q:=q) hd (le_of_not_ge far) (show |-a p|≤1 by simpa using abs_a_le p)
        (negGap.symm ▸ gaps.2)
      calc
        _ ≤ ‖AdS4CFT3.Twisted.KernelClearance.channel (b p) s q‖+
          ‖AdS4CFT3.Twisted.KernelClearance.channel (-a p) s q‖ := norm_sub_le _ _
        _ ≤ Real.cosh 1/δ+Real.cosh 1/δ := add_le_add E L
        _ = (2*Real.cosh 1)*δ⁻¹ := by ring
        _ ≤ _ := mul_le_mul (le_max_right ..) (by linarith : δ⁻¹≤1+δ⁻¹) (inv_nonneg.mpr hd.le) K.le

theorem actual_row_cap {N : ℕ} {p : Region} {t η : ℝ} {w : Point N}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) (δ : Fin N→ℝ) (hd : ∀ i,0<δ i)
    (edges : ∀ i j,i≠j → pairSafe p (δ i) (rpart w j-rpart w i) (apart w i+apart w j))
    (i j : Fin N) (ij : i≠j) :
    ‖coeff p (dif w i j)‖ ≤ jointScoreConst p*(1+(δ i)⁻¹) := by
  rw [original_score S]
  exact score_by_joint_clearance ha hb (hd i) (halfOk S i j) (edges i j ij)

theorem radial_diagonal_from_row {N : ℕ} (G : Fin N→Fin N→ℂ) (i : Fin N) {M : ℝ}
    (M0 : 0≤M) (bounds : ∀ j,i≠j → pairDiss G i j≤M) :
    radialBlock G i i≤(N:ℝ)*M := by
  simp only [radialBlock,Matrix.sub_apply,Matrix.diagonal_apply_eq,rowTotals]
  rw [←sum_erase_add _ _ (mem_univ i),add_sub_cancel_right]
  have H := sum_le_sum (s:=univ.erase i) (fun j h=>bounds j (mem_erase.mp h).1.symm)
  have cnt : (((univ.erase i).card:ℕ):ℝ)≤(N:ℝ) := by
    exact_mod_cast (by simpa using card_le_univ (univ.erase i) : (univ.erase i).card≤N)
  exact H.trans (by simpa using mul_le_mul_of_nonneg_right cnt M0)

theorem genuine_site_det_upper {N : ℕ} {p : Region} {t η : ℝ} {w : Point N}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) {k : ℝ} (hk : k≠0)
    (δ : Fin N→ℝ) (hd : ∀ i,0<δ i)
    (edges : ∀ i j,i≠j → pairSafe p (δ i) (rpart w j-rpart w i) (apart w i+apart w j)) :
    let G := fun i j => coeff p (dif w i j)
    (radialSchur k G).det ≤ ∏ i,siteCap N k (jointScoreConst p*(1+(δ i)⁻¹)) (2*cosFloor p) := by
  let G := fun i j => coeff p (dif w i j)
  let M := fun i => jointScoreConst p*(1+(δ i)⁻¹)
  have H := genuine_pair_symmetry S
  have Y (i j) : 0<pairDiss G i j := dissipative (S.1 i j)
  have M0 (i) : 0≤M i := mul_nonneg (jointScoreConst_pos p).le (by have := hd i;positivity)
  have cap := actual_row_cap ha hb S δ hd edges
  have γ := floor_positive p ha hb
  apply determinant_site_product (radialBlock G) (pairRe G) _ k
    (angular_posDef G H Y) (radialSchur_posDef k G hk H Y) (by positivity)
    (genuine_angular_floor ha hb S) M M0
  · intro i j
    by_cases eq : i=j
    · subst j;simp [real_diagonal_zero (pairRe G) (anti_conj_parts G H).1,M0]
    · exact (Complex.abs_re_le_norm _).trans (cap i j eq)
  · intro i
    exact radial_diagonal_from_row G i (M0 i) (fun j ij =>
      ((neg_le_abs _).trans (Complex.abs_im_le_norm _)).trans (cap i j ij))

#print axioms genuine_site_det_upper
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
