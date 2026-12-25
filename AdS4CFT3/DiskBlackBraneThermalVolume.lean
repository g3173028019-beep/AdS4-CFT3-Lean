import AdS4CFT3.DiskBlackBraneThermalUpper

/-!
# Uniform two-sided thermal-volume growth of the actual RT disk area

Let m=λ³. When λ≥16, exteriority at ray e=2/λ forces exp(u(e))<1/2.
The exact gradient cost up to that ray then forces a nonzero order-λ²
area excess. Together with an explicit off-shell competitor this gives
a two-sided large-disk bound without perturbative series, numerical
shooting or an assumption about the leading coefficient.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem near_anchor_slope_cost {t k p : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hth : t≤1/2)
    (hk : k<1) (h0 : 0≤k) : -p/2 ≤ sqrt (gram t k p) := by
  have A : 1/4 ≤ ang t := by
    unfold ang; nlinarith [mul_nonneg (sub_nonneg.mpr hth) (by linarith [ht.1] : 0≤1/2+t)]
  have X : 0≤ang t*k*(1+t*p)^2/(1-k) :=
    div_nonneg (mul_nonneg (mul_nonneg (ang_pos ht).le h0) (sq_nonneg _)) (sub_pos.mpr hk).le
  have H : (p/2)^2 ≤ gram t k p := by
    rw [gram_vacuum_plus hk]
    nlinarith [mul_nonneg (sub_nonneg.mpr A) (sq_nonneg p)]
  calc
    -p/2 = -(p/2) := by ring
    _ ≤ |p/2| := neg_le_abs _
    _ = sqrt ((p/2)^2) := (sqrt_sq_eq_abs _).symm
    _ ≤ sqrt (gram t k p) := sqrt_le_sqrt H

theorem partialArea_mono {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) (hm : 0<m) :
    MonotoneOn (partialArea m u p) (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (partialArea_cont (excess_cont s hm.le))
  · intro t ht; rw [interior_Icc] at ht
    exact (partialArea_deriv (excess_cont s hm.le) ht).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    rw [(partialArea_deriv (excess_cont s hm.le) ht).deriv]
    exact (excess_density_pos s hm ht).le

/-- A finite-interval geometric budget: bending toward the UV cannot
occur on a very short ray segment without an inverse-square area cost. -/
theorem near_anchor_area_cost {m e : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p)
    (hm : 0<m) (he : 0<e) (eh : e≤1/2) :
    -u e/2-e ≤ e^2*partialArea m u p e := by
  have e1 : e<1 := by linarith
  let F (t : ℝ) := e^2*partialArea m u p t+u t/2+t
  have D {t : ℝ} (ht : t∈Ioo (0:ℝ) e) :
      HasDerivAt F (e^2*excessDensity m u p t+p t/2+1) t := by
    have I : t∈Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans e1⟩
    exact (((partialArea_deriv (excess_cont s hm.le) I).const_mul (e^2)).fun_add
      ((s.tangent t I).div_const 2)).fun_add (hasDerivAt_id' t)
  have sub : Icc (0:ℝ) e ⊆ Icc 0 1 := fun _ h=>⟨h.1,h.2.trans e1.le⟩
  have M : MonotoneOn F (Icc (0:ℝ) e) := by
    apply monotoneOn_of_deriv_nonneg (f:=F) (convex_Icc _ _)
      (((continuousOn_const.mul ((partialArea_cont (excess_cont s hm.le)).mono sub)).add
        ((s.continuous.mono sub).div_const 2)).add continuousOn_id)
    · intro t ht; rw [interior_Icc] at ht; exact (D ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; rw [(D ht).deriv]
      have I : t∈Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans e1⟩
      have B := near_anchor_slope_cost (p:=p t) I (ht.2.le.trans eh) (s.exterior t ⟨ht.1,I.2.le⟩)
        (load_nonneg hm.le ht.1.le (u t))
      have E := (excess_density_pos s hm I).le
      have z : sqrt (gram t (load m t (u t)) (p t))=1+t^2*excessDensity m u p t := by
        unfold excessDensity; field_simp [ht.1.ne'] <;> ring
      rw [z] at B
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2.le 2) E]
  have S := M (show (0:ℝ)∈Icc 0 e from ⟨le_rfl,he.le⟩) (show e∈Icc (0:ℝ) e from ⟨he.le,le_rfl⟩) he.le
  have z : F 0=0 := by simp [F,partialArea,s.anchored]
  rw [z] at S
  dsimp only [F] at S
  linarith

theorem exterior_forces_drop {scale : ℝ} (hscale : 2≤scale) {u p : ℝ→ℝ}
    (s : Extremal (scale^3) u p) : u (2/scale)< -(1/2:ℝ) := by
  have sp : 0<scale := by linarith
  let e := 2/scale
  have E : e∈Ioc (0:ℝ) 1 := ⟨div_pos (by norm_num) sp,
    (div_le_iff₀ sp).mpr (by linarith)⟩
  have H := s.exterior e E
  have ce : exp (3*u e)=exp (u e)^3 := by
    rw [show 3*u e=u e+u e+u e by ring,exp_add,exp_add]
    ring
  have t3 : scale^3*e^3=8 := by unfold e; field_simp [sp.ne'] <;> ring
  have K : load (scale^3) e (u e)=8*exp (u e)^3 := by
    unfold load; rw [ce,←t3]; ring
  rw [K] at H
  have r : exp (u e)<1/2 := by
    by_contra g
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) (le_of_not_gt g) 3
    nlinarith
  change u e < - (1/2:ℝ)
  linarith [Real.add_one_le_exp (u e)]

theorem thermal_lower {scale : ℝ} (hscale : 16≤scale) {u p : ℝ→ℝ} (s : Extremal (scale^3) u p) :
    scale^2/32 ≤ excessArea (scale^3) u p := by
  let e := 2/scale
  have sp : 0<scale := by linarith
  have e0 : 0<e := div_pos (by norm_num) sp
  have e8 : e≤1/8 := (div_le_iff₀ sp).mpr (by linarith)
  have hm : 0<scale^3 := pow_pos sp 3
  have C := near_anchor_area_cost s hm e0 (by linarith : e≤1/2)
  have D : u e< -(1/2:ℝ) := exterior_forces_drop (by linarith) s
  have L : 1/8 ≤ e^2*partialArea (scale^3) u p e := by linarith
  have alg : e^2*(scale^2/32)=1/8 := by unfold e; field_simp [sp.ne'] <;> ring
  rw [←alg] at L
  have B := le_of_mul_le_mul_left L (sq_pos_of_pos e0)
  exact B.trans (partialArea_mono s hm (show e∈Icc (0:ℝ) 1 from ⟨e0.le,by linarith⟩)
    (show (1:ℝ)∈Icc 0 1 by norm_num) (by linarith))

theorem thermal_volume_bounds {scale : ℝ} (hscale : 16≤scale) {u p : ℝ→ℝ} (s : Extremal (scale^3) u p) :
    scale^2/32 ≤ excessArea (scale^3) u p ∧ excessArea (scale^3) u p ≤ (9*scale^2-3)/4 :=
  ⟨thermal_lower hscale s,thermal_upper (by linarith) s⟩

#print axioms thermal_volume_bounds
end AdS4CFT3.DiskThermal.BlackBrane
