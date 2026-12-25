import AdS4CFT3.TwistedFlavorUnconditionalRadialRate
/-!
# Same-gauge-node separation from quantized Bethe labels

Joint wall clearance regulates the off-diagonal *matter* kernel. A
distinct difficulty in the localization weight is the vector factor,
which can vanish for two coincident holonomies on a single gauge node.
We show that two probe colors which approach one another more closely
than the wall regulator must both lie in the angular interior. Every
scatterer, including the two self partners, then admits the same
holomorphic secant bound. Quantization yields an explicit lower bound
for the full complex-plane spacing, proportional to label distance in
this interior regime.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning

def colorDistance {N : ℕ} (w : Point N) (i j : Fin N) : ℝ :=
  |rpart w i-rpart w j| + |apart w i-apart w j|

def interiorSlope (p : Region) (δ : ℝ) : ℝ :=
  jointScoreConst p*(1+(cosFloor p*(δ/4))⁻¹)

theorem tiny_pair_interior {N : ℕ} {p : Region} {w : Point N} {t η δ : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) (hp : 0<δ)
    {i j : Fin N} (ij : i≠j) (clear : δ≤rowClear p w i)
    (close : colorDistance w i j<δ/4) :
    (∀ side,δ/4≤pointDepth p side (apart w i)) ∧ (∀ side,δ/4≤pointDepth p side (apart w j)) := by
  have checked := ((rowClear_optimal p w i).mp clear).2 j ij
  have angular := sine_gaps p ha hb (halfOk S i j)
  have radial : |rpart w j-rpart w i|<δ := by
    rw [abs_sub_comm]
    dsimp [colorDistance] at close
    linarith [abs_nonneg (apart w i-apart w j)]
  have ad : |apart w i-apart w j|≤δ/4 := by
    dsimp [colorDistance] at close;linarith [abs_nonneg (rpart w i-rpart w j)]
  rcases checked with no|⟨up,lo⟩
  · exact ((not_lt.mpr no) radial).elim
  · have u := up.trans angular.2.1
    have l := lo.trans angular.2.2.2
    constructor <;> intro side <;> cases side <;> simp [pointDepth] <;>
      linarith only [u,l,(abs_le.mp ad).1,(abs_le.mp ad).2]

theorem all_partners_interior {N : ℕ} {p : Region} {w : Point N} {t η δ : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) (hp : 0<δ)
    {i j : Fin N} (mi : ∀ side,δ/4≤pointDepth p side (apart w i))
    (mj : ∀ side,δ/4≤pointDepth p side (apart w j)) (l : Fin N) :
    |phaseRow p w i l-phaseRow p w j l| ≤ interiorSlope p δ*colorDistance w i j := by
  let q := fun θ=>affineCoord θ (apart w j+apart w l) (apart w i+apart w l)
  let r := fun θ=>affineCoord θ (rpart w j-rpart w l) (rpart w i-rpart w l)
  have qdom (θ : ℝ) (hθ : θ∈Set.Icc 0 1) : Independent.allowed p (q θ) :=
    affine_in (convex_Ioo ..) (halfOk S j l) (halfOk S i l) hθ
  have safeChord (θ : ℝ) (hθ : θ∈Set.Icc 0 1) :
      pairSafe p (cosFloor p*(δ/4)) (r θ) (q θ) := by
    right
    have e (a : Fin N) (m : ∀ side,δ/4≤pointDepth p side (apart w a)) :
        apart w a+apart w l∈Set.Icc (lower p+δ/4) (upper p-δ/4) := by
      have lo := m false
      have hi := m true
      simp [pointDepth] at lo hi
      have h := Baryonic.angles S l
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    have s := affine_in (convex_Icc ..) (e j mj) (e i mi) hθ
    change q θ∈Set.Icc _ _ at s
    have z := sine_gaps p ha hb (qdom θ hθ)
    have g := (floor_positive p ha hb).le
    exact ⟨(mul_le_mul_of_nonneg_left (by linarith only [s.2] : δ/4≤upper p-q θ) g).trans z.1,
      (mul_le_mul_of_nonneg_left (by linarith only [s.1] : δ/4≤q θ-lower p) g).trans z.2.2.1⟩
  have slope (θ : ℝ) (hθ : θ∈Set.Icc 0 1) : ‖coeff p (sa (r θ) (q θ))‖ ≤ interiorSlope p δ :=
    score_by_joint_clearance ha hb (mul_pos (floor_positive p ha hb) (by positivity)) (qdom θ hθ) (safeChord θ hθ)
  have h := phase_lipschitz_chord qdom slope
  simpa only [phaseRow,colorDistance,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using h

theorem label_span_vs_distance {N k : ℕ} {p : Region} {w : Point N} {η δ : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (S : State p (levelTime k hk) η w) (dp : 0<δ)
    {i j : Fin N} (ij : i<j) (clear : δ≤rowClear p w i) (close : colorDistance w i j<δ/4) :
    2*Real.pi*((j:ℝ)-(i:ℝ))≤((k:ℝ)+(N:ℝ)*interiorSlope p δ)*colorDistance w i j := by
  obtain ⟨lo,hi⟩ := tiny_pair_interior ha hb S dp ij.ne clear close
  have row := sum_le_sum (s:=univ) (fun l _=>(le_abs_self _).trans (all_partners_interior ha hb S dp lo hi l))
  have angle : apart w i-apart w j≤colorDistance w i j :=
    (le_abs_self _).trans (by dsimp [colorDistance];linarith only [abs_nonneg (rpart w i-rpart w j)])
  have angle' := mul_le_mul_of_nonneg_left angle (Nat.cast_nonneg k (α:=ℝ))
  rw [label_distance_identity hk S i j]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at row
  linarith only [add_le_add angle' row]

theorem actual_vector_spacing {N k : ℕ} {p : Region} {w : Point N} {η δ : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (S : State p (levelTime k hk) η w) (dp : 0<δ)
    {i j : Fin N} (ij : i<j) (clear : δ≤rowClear p w i) :
    min (δ/4) (2*Real.pi*((j:ℝ)-(i:ℝ))/((k:ℝ)+(N:ℝ)*interiorSlope p δ))≤colorDistance w i j := by
  by_cases close : colorDistance w i j<δ/4
  · have γ := floor_positive p ha hb
    have sp : 0 < interiorSlope p δ := mul_pos (jointScoreConst_pos p) (by positivity)
    have den : 0<(k:ℝ)+(N:ℝ)*interiorSlope p δ :=
      add_pos_of_pos_of_nonneg (by exact_mod_cast hk) (mul_nonneg (Nat.cast_nonneg _) sp.le)
    apply (min_le_right ..).trans ((div_le_iff₀ den).mpr _)
    simpa [mul_comm] using label_span_vs_distance ha hb hk S dp ij clear close
  · exact (min_le_left ..).trans (le_of_not_gt close)

#print axioms actual_vector_spacing
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
