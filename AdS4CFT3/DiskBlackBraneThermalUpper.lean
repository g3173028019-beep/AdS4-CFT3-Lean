import AdS4CFT3.DiskBlackBraneTrial

/-!
# A finite thermal upper bound independent of any small-mass expansion

Writing m=λ³, splitting the explicit comparator at t=1/λ bounds its
renormalized area by (9λ²−3)/4 for λ≥1. This uniform estimate has the
expected thermal-volume order λ²; it is not an asymptotic equality or
an assertion of the leading numerical coefficient.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

private theorem sqrt_split {a b g : ℝ} (ha : 0≤a) (hb : 0≤b) (hg : g≤1) :
    sqrt (1+g*(a+b^2)) ≤ 1+a/2+b := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · have G := mul_le_mul_of_nonneg_right hg (add_nonneg ha (sq_nonneg b))
    nlinarith [mul_nonneg ha hb,sq_nonneg a]

theorem trial_majorant {m t : ℝ} (hm : 0≤m) (ht : t∈Icc (0:ℝ) 1) :
    excessDensity m (trialU m) (trialP m) t ≤ (3/2)*m/trialD m t := by
  rcases eq_or_lt_of_le ht.1 with e | t0
  · subst t; simp [excessDensity,trialD]; positivity
  · let D := trialD m t
    have D0 : 0<D := trialD_pos hm ht.1
    have D1 : 1≤D := by unfold D trialD; linarith [mul_nonneg hm (pow_nonneg ht.1 3)]
    have TD := ht.2.trans D1
    let a := m*t^3/D^2
    let b := m*t^2/D
    have a0 : 0≤a := div_nonneg (mul_nonneg hm (pow_nonneg ht.1 _)) (sq_nonneg _)
    have b0 : 0≤b := div_nonneg (mul_nonneg hm (sq_nonneg _)) D0.le
    have g1 : ang t≤1 := by unfold ang; linarith [sq_nonneg t]
    have R := sqrt_split a0 b0 g1
    have G : gram t (load m t (trialU m t)) (trialP m t) = 1+ang t*(a+b^2) := by
      rw [trial_gram hm ht.1]
      dsimp only [a,b,D]
      field_simp [(trialD_pos hm ht.1).ne'] <;> ring
    unfold excessDensity
    rw [G]
    apply (div_le_iff₀ (sq_pos_of_pos t0)).mpr
    apply le_trans (by linarith : sqrt (1+ang t*(a+b^2))-1≤a/2+b)
    change m*t^3/D^2/2+m*t^2/D ≤ (3/2)*m/D*t^2
    field_simp [D0.ne']
    nlinarith [mul_nonneg (mul_nonneg hm (sq_nonneg t)) (sub_nonneg.mpr TD)]

theorem trial_small_majorant {m t : ℝ} (hm : 0≤m) (ht : t∈Icc (0:ℝ) 1) :
    excessDensity m (trialU m) (trialP m) t ≤ (3/2)*m := by
  apply (trial_majorant hm ht).trans
  apply (div_le_iff₀ (trialD_pos hm ht.1)).mpr
  unfold trialD
  nlinarith [mul_nonneg (sq_nonneg m) (pow_nonneg ht.1 3)]

theorem trial_outer_majorant {m t : ℝ} (hm : 0≤m) (ht : t∈Ioc (0:ℝ) 1) :
    excessDensity m (trialU m) (trialP m) t ≤ (3/2)/t^3 := by
  apply (trial_majorant hm (Ioc_subset_Icc_self ht)).trans
  apply (div_le_div_iff₀ (trialD_pos hm ht.1.le) (pow_pos ht.1 3)).mpr
  unfold trialD
  ring_nf
  linarith

private theorem inverse_cube_area {a : ℝ} (ha : 0<a) (a1 : a≤1) :
    (∫ t in a..1, (3/2:ℝ)/t^3) = 3/(4*a^2)-3/4 := by
  have C : ContinuousOn (fun t:ℝ=> -3/(4*t^2)) (Icc a 1) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
      (fun t ht=>mul_ne_zero (by norm_num : (4:ℝ)≠0) (pow_ne_zero 2 (ha.trans_le ht.1).ne'))
  have D (t : ℝ) (ht : t∈Ioo a 1) : HasDerivAt (fun t:ℝ=> -3/(4*t^2)) ((3/2)/t^3) t := by
    apply ((hasDerivAt_const t (-3:ℝ)).fun_div (((hasDerivAt_id' t).fun_pow 2).const_mul 4)
      (mul_ne_zero (by norm_num : (4:ℝ)≠0) (pow_ne_zero 2 (ha.trans ht.1).ne'))).congr_deriv
    field_simp [(ha.trans ht.1).ne'] <;> ring
  have I : IntervalIntegrable (fun t:ℝ=>(3/2)/t^3) volume a 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le a1]
    exact continuousOn_const.div (continuousOn_id.pow 3) (fun t ht=>pow_ne_zero 3 (ha.trans_le ht.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le a1 C D I]
  ring

theorem thermal_upper {scale : ℝ} (hscale : 1≤scale) {u p : ℝ→ℝ} (s : Extremal (scale^3) u p) :
    excessArea (scale^3) u p ≤ (9*scale^2-3)/4 := by
  have l0 : 0<scale := zero_lt_one.trans_le hscale
  let a := 1/scale
  let m := scale^3
  let F := excessDensity m (trialU m) (trialP m)
  have hm : 0<m := pow_pos l0 3
  have a0 : 0<a := one_div_pos.mpr l0
  have a1 : a≤1 := by unfold a; exact (div_le_iff₀ l0).mpr (by linarith)
  have C := (trial_competitor hm.le).finite
  have I {x y : ℝ} (hx : 0≤x) (hxy : x≤y) (hy : y≤1) : IntervalIntegrable F volume x y := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hxy]
    exact C.mono (fun z hz=>⟨hx.trans hz.1,hz.2.trans hy⟩)
  have I₁ := I le_rfl a0.le a1
  have I₂ := I a0.le a1 le_rfl
  have G : IntervalIntegrable (fun t:ℝ=>(3/2)/t^3) volume a 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le a1]
    exact continuousOn_const.div (continuousOn_id.pow 3) (fun t ht=>pow_ne_zero 3 (a0.trans_le ht.1).ne')
  have B₁ := intervalIntegral.integral_mono_on (g:=fun _ :ℝ=>(3/2)*m) a0.le I₁ intervalIntegrable_const
    (fun t ht=>trial_small_majorant hm.le ⟨ht.1,ht.2.trans a1⟩)
  have B₂ := intervalIntegral.integral_mono_on a1 I₂ G
    (fun t ht=>trial_outer_majorant hm.le ⟨a0.trans_le ht.1,ht.2⟩)
  rw [intervalIntegral.integral_const] at B₁
  rw [inverse_cube_area a0 a1] at B₂
  apply (exact_trial_upper s hm).trans
  change (∫ t in (0:ℝ)..1,F t)≤_
  rw [←intervalIntegral.integral_add_adjacent_intervals I₁ I₂]
  have alg : a*((3/2)*m)+(3/(4*a^2)-3/4)=(9*scale^2-3)/4 := by
    unfold a m; field_simp [l0.ne'] <;> ring
  rw [←alg]
  simpa only [sub_zero,smul_eq_mul] using add_le_add B₁ B₂

#print axioms thermal_upper
end AdS4CFT3.DiskThermal.BlackBrane
