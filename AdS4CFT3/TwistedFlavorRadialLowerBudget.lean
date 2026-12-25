import AdS4CFT3.TwistedFlavorQuantitativeRadialEscape
import AdS4CFT3.TwistedFlavorRadialDeterminantCriterion
import AdS4CFT3.TwistedFlavorStiffFloor
/-!
# Genuine finite-rank radial determinant with no spacing input

An exponential lower curvature bound holds in the original strict
four-flavor chamber. Ordered colors telescope its cost to twice the
true escape radius. The exact diagonal radial force and inverse
Möbius relation control the one angular denominator, without requiring
the selected color to stay uniformly away from either wall.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter Matrix Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology Matrix

def physicalEdgeFloor (p : Region) : ℝ :=
  cosFloor p*(a p+b p)*(Real.sin p.α^2/2)/70

theorem edge_floor_pos (p : Region) (ha : 0<p.α) (hb : 0<p.β) : 0<physicalEdgeFloor p := by
  have h₁ := floor_positive p ha hb
  have h₂ := sumpos p
  have h₃ := Real.sin_pos_of_pos_of_lt_pi ha p.απ
  unfold physicalEdgeFloor
  positivity

theorem true_neighbor_floor {n k : ℕ} {p : Region} (ha : 0<p.α) (hb : 0<p.β)
    (hk : 0<k) {η : ℝ} {w : Point (n+1)} (S : State p (levelTime k hk) η w) (i : Fin n) :
    physicalEdgeFloor p*Real.exp (-(rpart w i.castSucc-rpart w i.succ)) ≤
      -(coeff p (dif w i.castSucc i.succ)).im := by
  let q := apart w i.succ+apart w i.castSucc
  let s := rpart w i.castSucc-rpart w i.succ
  have dist : 0≤s := sub_nonneg.mpr ((strict_order hk S).antitone (Fin.castSucc_le_succ _))
  have allowed := halfOk S i.succ i.castSucc
  have m : Real.sin p.α^2/2 ≤ 1+a p*b p := by
    unfold a b
    nlinarith only [sq_nonneg (Real.cos p.α+Real.cos p.β),Real.sin_sq_add_cos_sq p.α,
      Real.sin_sq_add_cos_sq p.β,sq_nonneg (Real.sin p.β)]
  have m1 : Real.sin p.α^2/2≤1 := by
    nlinarith only [Real.sin_sq_add_cos_sq p.α,sq_nonneg (Real.cos p.α)]
  have W := genuine_curv_floor allowed (div_nonneg (sq_nonneg _) (by norm_num)) m1 m dist
  have cosine := floor_bound p ha hb ⟨allowed.1.le,allowed.2.le⟩
  have compare : physicalEdgeFloor p ≤ Real.cos q*(a p+b p)*(Real.sin p.α^2/2)/70 := by
    unfold physicalEdgeFloor
    gcongr
    · exact (sumpos p).le
  have pair := (anti_conj_parts (fun i j => coeff p (dif w i j)) (genuine_pair_symmetry S)).2 i.castSucc i.succ
  change -(coeff p (dif w i.succ i.castSucc)).im = -(coeff p (dif w i.castSucc i.succ)).im at pair
  rw [←pair,pairedDif S]
  exact (mul_le_mul_of_nonneg_right compare (Real.exp_pos _).le).trans W

theorem genuine_span_bound {n k : ℕ} {p : Region} (ha : 0<p.α) (hb : 0<p.β)
    (hk : 0<k) {η : ℝ} {w : Point (n+1)} (S : State p (levelTime k hk) η w)
    (b : Fin (n+1)) :
    let G := fun i j => coeff p (dif w i j)
    (k:ℝ)^2/(angularBlock G b b)*(physicalEdgeFloor p/2)^n*
      Real.exp (-(rpart w 0-rpart w (Fin.last n))) ≤ (radialSchur (k:ℝ) G).det := by
  have kn : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have T := physical_diameter_det kn (fun i j=>coeff p (dif w i j)) (genuine_pair_symmetry S)
    (fun i j=>dissipative (S.1 i j)) b (fun i=> -rpart w i) (edge_floor_pos p ha hb)
    (fun i => by simpa only [neg_sub_neg,pairDiss] using true_neighbor_floor ha hb hk S i)
  simpa only [neg_sub_neg] using T

/-- The force bound involves only the rank, the level-time and the
already-derived escape radius, not any clearance or nearest gap. -/
theorem genuine_diag_force_from_radius {N : ℕ} {p : Region} {η t : ℝ}
    (hη : Independent.allowed p η) (ht : 0<t) {w : Point N}
    (S : State p t η w) {R : ℝ} (R0 : 0≤R) (radius : ∀ i,|rpart w i|≤R)
    {D : ℝ} (D0 : 0≤D)
    (up : ∀ {q},Independent.allowed p q → q≤upper p-bandMargin p η η → ∀ s,radK p s q≤D)
    (lo : ∀ {q},Independent.allowed p q → lower p+bandMargin p η η≤q → ∀ s,-D≤radK p s q)
    (i : Fin N) :
    |radK p 0 (2*apart w i)|≤R/t+(N:ℝ)*D+D := by
  have m := Baryonic.margin_on (A:=η) (B:=η) hη.1 hη.2
  exact diagEstimateCentered ht le_rfl R0 (η/2) D D0
    (fun i j h => lo (halfOk S i j) (by linarith [m.2.2,(Baryonic.angles S j).1]) _)
    (fun i j h => up (halfOk S i j) (by linarith [m.2.1,(Baryonic.angles S j).2]) _)
    (radialEq S) radius i

theorem self_slope_from_force {N : ℕ} {p : Region} {t η : ℝ} {w : Point N}
    (S : State p t η w) (i : Fin N) {M : ℝ} (force : |radK p 0 (2*apart w i)|≤M) :
    -(coeff p (dif w i i)).im ≤ 2*(1+Real.exp M)/(a p+b p) := by
  have q : Independent.allowed p (2*apart w i) := by simpa only [two_mul] using halfOk S i i
  have gap := sineClearance q force
  have g : 0<sineGap p M := div_pos (sumpos p) (by positivity)
  have uc : sineGap p M≤b p-Real.sin (2*apart w i) := by linarith [gap.2]
  have lc : sineGap p M≤a p+Real.sin (2*apart w i) := by linarith [gap.1]
  rw [pairedDif S,sub_self,←two_mul,diagonal_dissipation q]
  have both := add_le_add (inv_anti₀ g uc) (inv_anti₀ g lc)
  have h : 0≤(b p-Real.sin (2*apart w i))⁻¹+(a p+Real.sin (2*apart w i))⁻¹ :=
    add_nonneg (inv_nonneg.mpr (g.le.trans uc)) (inv_nonneg.mpr (g.le.trans lc))
  calc
    _ ≤ 1*((sineGap p M)⁻¹+(sineGap p M)⁻¹) := by
      simpa [one_div] using mul_le_mul (Real.cos_le_one _) both h zero_le_one
    _ = _ := by unfold sineGap;rw [inv_div];ring

def rowPrefactor (p : Region) (N : ℕ) : ℝ := ((N:ℝ)*(3/cosFloor p^2)+1)*4/(a p+b p)

theorem angular_diagonal_budget {N : ℕ} {p : Region} {t η : ℝ} {w : Point N}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) (b : Fin N) {M : ℝ}
    (M0 : 0≤M) (force : |radK p 0 (2*apart w b)|≤M) :
    let G := fun i j => coeff p (dif w i j)
    angularBlock G b b ≤ rowPrefactor p N * Real.exp M := by
  let G := fun i j => coeff p (dif w i j)
  have row := sum_le_sum (s:=univ) (fun j _ => genuine_row_bound ha hb S b j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at row
  have diag : angularBlock G b b ≤ ((N:ℝ)*(3/cosFloor p^2)+1)*pairDiss G b b := by
    simp [angularBlock,rowTotals,Matrix.add_apply,G]
    change (∑ x,pairDiss G b x)+pairDiss G b b ≤ _
    nlinarith only [row]
  have e := self_slope_from_force S b force
  have exp1 : 1≤Real.exp M := Real.one_le_exp_iff.mpr M0
  have de := sumpos p
  have r0 : 0≤(N:ℝ)*(3/cosFloor p^2)+1 := by positivity
  have top : pairDiss G b b ≤ 4*Real.exp M/(a p+Independent.b p) := by
    apply e.trans
    apply div_le_div_of_nonneg_right _ de.le
    linarith
  exact diag.trans ((mul_le_mul_of_nonneg_left top r0).trans_eq (by dsimp [rowPrefactor];ring))

#print axioms genuine_span_bound
#print axioms genuine_diag_force_from_radius
#print axioms angular_diagonal_budget
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
