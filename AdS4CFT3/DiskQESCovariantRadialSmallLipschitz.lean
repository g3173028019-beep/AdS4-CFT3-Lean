import AdS4CFT3.DiskQESCovariantRadialNormalized

/-! # Quantitative small-source control of the actual radial inverse

The normalized current system is nonsingular. On the actual
closed box |h|, |Y_s|, |Y_t| ≤ 1/16 the two slope maps have
uniform bounds and small Lipschitz constants with respect to
height and spatial current (the temporal current is fixed by
its own tail equation). The spatial variation is weighted by
t², so radial integration gives a strict contraction factor,
rather than requiring a spurious uniform small slope derivative.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_inverse_redshift_small {h : ℝ} (H : |h|≤1/16):
    0<radialInverseRedshift h ∧ radialInverseRedshift h≤2 := by
  unfold radialInverseRedshift
  refine ⟨exp_pos _,?_⟩
  have E:2*h≤1/8:=by linarith only [(abs_le.mp H).2]
  calc
    exp (2*h)≤exp (1/8):=exp_le_exp.mpr E
    _≤1/(1-1/8):=Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _≤2:=by norm_num

theorem radial_inverse_redshift_small_lipschitz {h h' : ℝ}
    (H : |h|≤1/16) (H' : |h'|≤1/16):
    |radialInverseRedshift h-radialInverseRedshift h'|≤4*|h-h'| := by
  have D(x:ℝ):HasDerivAt radialInverseRedshift (2*radialInverseRedshift x) x:=by
    unfold radialInverseRedshift
    simpa only [id_eq,one_mul,mul_comm] using ((hasDerivAt_id x).const_mul (2:ℝ)).exp
  have E:∀x∈Icc (-(1/16:ℝ)) (1/16),‖deriv radialInverseRedshift x‖≤4:=by
    intro x X
    rw [(D x).deriv,Real.norm_eq_abs,abs_of_nonneg (by unfold radialInverseRedshift;positivity)]
    linarith only [(radial_inverse_redshift_small (abs_le.mpr X)).2]
  have Z:=Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ) (f:=radialInverseRedshift)
    (fun x _=>(D x).differentiableAt) E (convex_Icc _ _) (abs_le.mp H') (abs_le.mp H)
  simpa only [Real.norm_eq_abs] using Z

theorem radial_small_inverse_sqrt_control {g g' : ℝ}
    (G : (1/4:ℝ)≤g) (G' : (1/4:ℝ)≤g'):
    0≤(sqrt g)⁻¹ ∧ (sqrt g)⁻¹≤2 ∧
    |(sqrt g)⁻¹-(sqrt g')⁻¹|≤4*|g-g'| := by
  have X: (1/2:ℝ)≤sqrt g:=by
    rw [←sqrt_sq (by norm_num : 0≤(1/2:ℝ))]
    apply sqrt_le_sqrt
    norm_num
    exact G
  have X': (1/2:ℝ)≤sqrt g':=by
    rw [←sqrt_sq (by norm_num : 0≤(1/2:ℝ))]
    apply sqrt_le_sqrt
    norm_num
    exact G'
  have X0:0<sqrt g:=lt_of_lt_of_le (by norm_num) X
  have X0':0<sqrt g':=lt_of_lt_of_le (by norm_num) X'
  refine ⟨(inv_pos.mpr X0).le,?_,?_⟩
  · rw [←one_div]
    exact (div_le_iff₀ X0).mpr (by linarith only [X])
  have A:sqrt g*sqrt g'*(sqrt g+sqrt g')≥1/4:=by
    have J:sqrt g*sqrt g'≥1/4:=by
      nlinarith only [mul_le_mul X X' (by norm_num) X0.le]
    have L:sqrt g+sqrt g'≥1:=by linarith only [X,X']
    nlinarith only [mul_le_mul J L (by norm_num) (by positivity : 0≤sqrt g*sqrt g')]
  have A0:0<sqrt g*sqrt g'*(sqrt g+sqrt g'):=by positivity
  have E:(sqrt g)⁻¹-(sqrt g')⁻¹=(g'-g)/(sqrt g*sqrt g'*(sqrt g+sqrt g')):=by
    field_simp [X0.ne',X0'.ne',A0.ne', (show sqrt g+sqrt g'≠0 by positivity)]
    nlinarith only [sq_sqrt (show 0≤g by linarith only [G]),sq_sqrt (show 0≤g' by linarith only [G'])]
  rw [E,abs_div,abs_of_pos A0,abs_sub_comm]
  apply (div_le_iff₀ A0).mpr
  nlinarith only [mul_le_mul_of_nonneg_left A (abs_nonneg (g-g'))]

theorem radial_small_gap_lipschitz {t h h' y y' k d : ℝ} (T : t∈Icc (0:ℝ) 1)
    (H : |h|≤1/16) (H' : |h'|≤1/16) (Y : |y|≤1/16) (Y' : |y'|≤1/16) (K : |k|≤1/16)
    (D : |h-h'|≤d) (E : |y-y'|≤d):
    |radialNormalizedGap t h y k-radialNormalizedGap t h' y' k|≤(9/64)*d := by
  obtain ⟨_,_,W0,W1⟩:=radial_normalized_weight_bounds T
  have d0:0≤d:=(abs_nonneg _).trans D
  have K2:k^2≤(1/16:ℝ)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) K 2
  have E1:|y+y'|≤1/8:=(abs_add_le _ _).trans (by linarith only [Y,Y'])
  have E2:|y'-y|≤d:=by rwa [abs_sub_comm]
  have R:|radialInverseRedshift h-radialInverseRedshift h'|≤4*d:=
    (radial_inverse_redshift_small_lipschitz H H').trans (mul_le_mul_of_nonneg_left D (by norm_num))
  have F:radialNormalizedGap t h y k-radialNormalizedGap t h' y' k=
    radialGapWeight t*((y'-y)*(y'+y)+(radialInverseRedshift h-radialInverseRedshift h')*k^2):=by
    unfold radialNormalizedGap;ring
  rw [F,abs_mul,abs_of_nonneg W0]
  have A:|(y'-y)*(y'+y)|≤d*(1/8):=by
    rw [abs_mul]
    exact mul_le_mul E2 (by rwa [add_comm]) (abs_nonneg _) d0
  have B:|(radialInverseRedshift h-radialInverseRedshift h')*k^2|≤4*d*((1/16:ℝ)^2):=by
    rw [abs_mul,abs_of_nonneg (sq_nonneg k)]
    exact mul_le_mul R K2 (sq_nonneg _) (by positivity)
  calc
    radialGapWeight t*|_+_|≤1*|_+_|:=mul_le_mul_of_nonneg_right W1 (abs_nonneg _)
    _≤(9/64)*d:=by
      rw [one_mul]
      exact (abs_add_le _ _).trans (by linarith only [A,B])

theorem radial_small_inverse_gap_control {t h h' y y' k d : ℝ} (T : t∈Icc (0:ℝ) 1)
    (H : |h|≤1/16) (H' : |h'|≤1/16) (Y : |y|≤1/16) (Y' : |y'|≤1/16) (K : |k|≤1/16)
    (D : |h-h'|≤d) (E : |y-y'|≤d):
    (sqrt (radialNormalizedGap t h y k))⁻¹≤2 ∧
    (sqrt (radialNormalizedGap t h' y' k))⁻¹≤2 ∧
    |(sqrt (radialNormalizedGap t h y k))⁻¹-(sqrt (radialNormalizedGap t h' y' k))⁻¹|≤(9/16)*d := by
  have G: (1/4:ℝ)≤radialNormalizedGap t h y k:=
    (by norm_num : (1/4:ℝ)≤3/4).trans (radial_normalized_gap_spatial_bound T (Y.trans (by norm_num)))
  have G': (1/4:ℝ)≤radialNormalizedGap t h' y' k:=
    (by norm_num : (1/4:ℝ)≤3/4).trans (radial_normalized_gap_spatial_bound T (Y'.trans (by norm_num)))
  obtain ⟨_,Q,R⟩:=radial_small_inverse_sqrt_control G G'
  obtain ⟨_,Q',_⟩:=radial_small_inverse_sqrt_control G' G
  have B:=radial_small_gap_lipschitz T H H' Y Y' K D E
  exact ⟨Q,Q', R.trans (by linarith only [B])⟩

#print axioms radial_small_inverse_gap_control
end AdS4CFT3.DiskQES.Covariant
