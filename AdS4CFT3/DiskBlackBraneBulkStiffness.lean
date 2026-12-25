import AdS4CFT3.DiskBlackBraneUnrestrictedPerimeter

/-!
# Explicit normal-displacement stiffness on a compact exterior cylinder

The optical warp curvature is not just positive: dκ/dz =
(B/z²)(2+Mz³) ≥ 2/z_max². The true calibrating divergence therefore
separates at least linearly from zero with distance to the leaf. After
restricting to a compact annulus the coefficient has a positive minimum.
This turns the finite-perimeter area defect into quantitative bulk control.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem opticalStretch_ge_one {M z : ℝ} (hM : 0≤M) (Z : z∈exteriorHeight M) : 1≤opticalStretch M z := by
  have A : (1:ℝ)≤radialMetric M z := (le_div_iff₀ (sub_pos.mpr Z.2)).mpr (by nlinarith only [mul_nonneg hM (pow_nonneg Z.1.le 3)])
  have S := opticalStretch_sq Z.2; have P := opticalStretch_pos Z.2
  exact (sq_le_sq₀ zero_le_one P.le).mp (by simpa only [one_pow,S] using A)

theorem opticalDensity_box_floor {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) {z : ℝ} (Z : z∈Icc B.lower B.upper) :
    1/B.upper^2≤opticalDensity M z := by
  have E := B.exterior_mem hM Z
  exact (one_div_le_one_div_of_le (sq_pos_of_pos E.1) (pow_le_pow_left₀ E.1.le Z.2 2)).trans
    (div_le_div_of_nonneg_right (opticalStretch_ge_one hM E) (sq_nonneg z))

theorem warpSlope_box_secant {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) {x y : ℝ}
    (hx : x∈Icc B.lower B.upper) (hy : y∈Icc B.lower B.upper) (xy : x≤y) :
    2/B.upper^2*(y-x)≤warpSlope M y-warpSlope M x := by
  let F (s : ℝ) := warpSlope M s-(2/B.upper^2)*s
  have D (s : ℝ) (hs : s∈Icc B.lower B.upper) :
      HasDerivAt F (opticalDensity M s*(2+M*s^3)-2/B.upper^2) s := by
    have E := B.exterior_mem hM hs
    simpa only [mul_one] using (warpSlope_d E.1 E.2).fun_sub ((hasDerivAt_id' s).const_mul (2/B.upper^2))
  have monotone : MonotoneOn F (Icc B.lower B.upper) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s hs=>(D s hs).continuousAt.continuousWithinAt)
    · intro s hs; exact (D s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have I := interior_subset hs; rw [(D s I).deriv]
      have E := B.exterior_mem hM I
      have W := opticalDensity_box_floor B hM I
      have V := mul_nonneg (opticalDensity_pos E.1 E.2).le (mul_nonneg hM (pow_nonneg E.1.le 3))
      calc 0 ≤ 2*(opticalDensity M s-1/B.upper^2)+opticalDensity M s*(M*s^3) :=
             add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr W)) V
           _ = _ := by ring
  have G := monotone hx hy xy; unfold F at G
  linarith only [G]

theorem warpSlope_box_abs {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) {x y : ℝ}
    (hx : x∈Icc B.lower B.upper) (hy : y∈Icc B.lower B.upper) :
    2/B.upper^2*|y-x|≤|warpSlope M y-warpSlope M x| := by
  rcases le_total x y with xy|yx
  · rw [abs_of_nonneg (sub_nonneg.mpr xy)]
    exact (warpSlope_box_secant B hM hx hy xy).trans (le_abs_self _)
  · rw [abs_sub_comm y x,abs_sub_comm (warpSlope M y),abs_of_nonneg (sub_nonneg.mpr yx)]
    exact (warpSlope_box_secant B hM hy hx yx).trans (le_abs_self _)

theorem compact_normal_floor {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) :
    ∃ν>0,∀x∈Icc B.a B.b,ν≤leafNormalZ M R x := by
  have C : ContinuousOn (leafNormalZ M R) (Icc B.a B.b) := fun x hx=>(leafNormal_contAt hM hr (B.radial_mem hx)).2.continuousWithinAt
  obtain ⟨x,hx,H⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr B.radial.le) C
  exact ⟨_,leafNormalZ_pos hM hr (B.radial_mem hx),fun y hy=>H hy⟩

def boxStiffness {M R : ℝ} (B : ExteriorBox M R) (ν : ℝ) := B.a*ν*(1/B.upper^2)*(2/B.upper^2)

theorem boxStiffness_pos {M R : ℝ} (B : ExteriorBox M R) {ν : ℝ} (hp : 0<ν) : 0<boxStiffness B ν := by
  have u := B.lowPos.trans B.deep
  unfold boxStiffness; exact mul_pos (mul_pos (mul_pos B.aPos hp) (one_div_pos.mpr (sq_pos_of_pos u))) (div_pos (by norm_num) (sq_pos_of_pos u))

theorem true_flow_stiffness {M R ν : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) (hp : 0<ν)
    (floor : ∀ρ∈Icc B.a B.b,ν≤leafNormalZ M R ρ) {ρ z : ℝ} (hx : ρ∈Icc B.a B.b) (hz : z∈Icc B.lower B.upper) :
    boxStiffness B ν*|z-properAltitude M R ρ|≤|cylinderDivergence M R ρ z| := by
  have E := B.exterior_mem hM hz; have X := B.radial_mem hx
  have pz := (opticalDensity_pos E.1 E.2).le; have pn := (leafNormalZ_pos hM hr X).le
  have low : B.a*ν*(1/B.upper^2)≤ρ*(opticalDensity M z*leafNormalZ M R ρ) := by
    have U := mul_le_mul (mul_le_mul hx.1 (floor ρ hx) hp.le X.1.le) (opticalDensity_box_floor B hM hz) (by positivity) (mul_nonneg X.1.le pn)
    linarith only [U]
  have K := mul_le_mul low (warpSlope_box_abs B hM (B.holdsLeaf ρ hx) hz) (mul_nonneg (by positivity) (abs_nonneg _)) (mul_nonneg X.1.le (mul_nonneg pz pn))
  unfold cylinderDivergence reducedDivergence
  rw [abs_mul,abs_of_nonneg X.1.le,abs_mul,abs_of_nonneg (mul_nonneg pz pn)]
  unfold boxStiffness
  linarith only [K]

#print axioms true_flow_stiffness
end AdS4CFT3.DiskThermal.BlackBrane
