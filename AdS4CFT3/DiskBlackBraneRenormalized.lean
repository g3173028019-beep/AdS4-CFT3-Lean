import AdS4CFT3.DiskBlackBraneUVJet

/-!
# Actual renormalized area of any smooth exterior thermal disk

The cutoff is physical height `z = R exp(u(e)) e`, not angular
coordinate `e`. No perturbative small-mass bound or expansion of
the surface in the mass is used. For positive mass the finite area
excess above the vacuum hemisphere is strictly positive.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def excessDensity (m : ℝ) (u p : ℝ → ℝ) (t : ℝ) : ℝ :=
  (sqrt (gram t (load m t (u t)) (p t))-1)/t^2

def excessArea (m : ℝ) (u p : ℝ→ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, excessDensity m u p t

def physicalCut (m : ℝ) (u p : ℝ → ℝ) (e : ℝ) : ℝ :=
  (∫ t in e..1, lagrangian t (load m t (u t)) (p t)) - exp (-u e)/e

theorem excess_derivScale {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Tendsto (fun t=>excessDensity m u p t/t) (𝓝[>] (0:ℝ)) (𝓝 (m/2)) := by
  apply (uv_norm_cubic s hm).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  unfold excessDensity
  field_simp [ht.1.ne'] <;> ring

theorem excess_cont {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) (hm : 0≤m) :
    ContinuousOn (excessDensity m u p) (Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with z|t0
  · subst t
    apply ContinuousWithinAt.mono (s:=Icc (0:ℝ) 1) (t:=Ici 0) _ Icc_subset_Ici_self
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto (excessDensity m u p) _ (𝓝 (excessDensity m u p 0))
    have h0 : excessDensity m u p 0=0 := by simp [excessDensity]
    rw [h0]
    exact uv_norm_quadratic s hm
  · have C : ContinuousOn (excessDensity m u p) (Ioc 0 1) :=
      ((continuous_sqrt.comp_continuousOn (path_gram_cont s)).sub continuousOn_const).div
        (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 ht.1.ne')
    apply (C t ⟨t0,ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds t0).filter_mono
      (nhdsWithin_le_nhds (s:=Icc 0 1))] with y hy y0
    exact ⟨y0,hy.2⟩

theorem excess_density_pos {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) (hm : 0<m)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0<excessDensity m u p t := by
  let k := load m t (u t)
  have e : k<1 := s.exterior t ⟨ht.1,ht.2.le⟩
  have k0 : 0<k := mul_pos (mul_pos hm (exp_pos _)) (pow_pos ht.1 _)
  have J := incline_pos s ⟨ht.1,ht.2.le⟩
  have q : 0 < ang t * k * (1+t*p t)^2/(1-k) :=
    div_pos (mul_pos (mul_pos (ang_pos ht) k0) (sq_pos_of_pos J)) (sub_pos.mpr e)
  have g : 1 < gram t k (p t) := by
    rw [gram_vacuum_plus e]
    linarith [mul_nonneg (ang_pos ht).le (sq_nonneg (p t))]
  have r : 1 < sqrt (gram t k (p t)) := by
    simpa using Real.sqrt_lt_sqrt (show (0:ℝ)≤1 by norm_num) g
  exact div_pos (sub_pos.mpr r) (sq_pos_of_pos ht.1)

theorem excess_positive {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) (hm : 0<m) :
    0 < excessArea m u p := by
  apply intervalIntegral.integral_pos zero_lt_one (excess_cont s hm.le)
  · intro t ht
    rcases lt_or_eq_of_le ht.2 with h | z
    · exact (excess_density_pos s hm ⟨ht.1,h⟩).le
    · subst t; simp [excessDensity,axis_gram]
  · exact ⟨1/2,by norm_num,excess_density_pos s hm (by norm_num : (1/2:ℝ)∈Ioo 0 1)⟩

theorem fixed_perimeter_cubic {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) (hm : 0 ≤ m) :
    Tendsto (fun t=>(exp (-u t)-1)/t^3) (𝓝[>] (0:ℝ)) (𝓝 (-(boundaryMomentum m u p)/3)) := by
  have X := (continuous_exp.tendsto (-0)).comp (uv_height s).neg
  have T : Tendsto (fun t=>exp (-u t)) (𝓝[>] (0:ℝ)) (𝓝 1) := by simpa [Function.comp_def] using X
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun t=> -p t*exp (-u t)) (g':=fun t:ℝ=>3*t^2)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    apply (((s.tangent t ht).neg.exp).sub_const 1).congr_deriv
    simp only [Pi.neg_apply]; ring
  · exact Eventually.of_forall fun t => by
      convert (hasDerivAt_id' t).fun_pow 3 using 1 <;> norm_num
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ht.1.ne')
  · simpa using T.sub_const 1
  · simpa using uv_id.pow 3
  · have L := (((uv_scaledSlope s hm).neg.mul T).div_const 3)
    rw [mul_one] at L
    apply L.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    field_simp [ht.1.ne'] <;> ring

theorem fixed_perimeter_vanishes {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) (hm : 0 ≤ m) :
    Tendsto (fun t=>(exp (-u t)-1)/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have L := (fixed_perimeter_cubic s hm).mul (uv_id.pow 2)
  norm_num only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  field_simp [ht.1.ne'] <;> ring

theorem exact_cutoff {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) (hm : 0 ≤ m)
    {e : ℝ} (he : e ∈ Ioo (0:ℝ) 1) :
    physicalCut m u p e =
      (∫ t in e..1,excessDensity m u p t)-1-(exp (-u e)-1)/e := by
  have cs := (excess_cont s hm).mono (show Icc e 1 ⊆ Icc (0:ℝ) 1 from
    fun t h => ⟨he.1.le.trans h.1,h.2⟩)
  have E : IntervalIntegrable (excessDensity m u p) volume e 1 := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le he.2.le]
  have V : IntervalIntegrable (fun t:ℝ=>1/t^2) volume e 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le he.2.le]
    exact continuousOn_const.div (continuousOn_id.pow 2) (fun t h=>pow_ne_zero 2 (he.1.trans_le h.1).ne')
  have prim : (∫t in e..1,1/t^2)=1/e-1 := by
    have C : ContinuousOn (fun t:ℝ=> -1/t) (Icc e 1) :=
      continuousOn_const.div continuousOn_id (fun t h=>(he.1.trans_le h.1).ne')
    have d (t : ℝ) (h : t ∈ Ioo e 1) : HasDerivAt (fun x:ℝ=> -1/x) (1/t^2) t := by
      apply ((hasDerivAt_const t (-1:ℝ)).fun_div (hasDerivAt_id' t) (he.1.trans h.1).ne').congr_deriv
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.2.le C d V]
    ring
  have split : (fun t=>lagrangian t (load m t (u t)) (p t)) =
      fun t=>excessDensity m u p t+1/t^2 := by
    funext t; unfold lagrangian excessDensity; ring
  unfold physicalCut
  rw [split,intervalIntegral.integral_add E V,prim]
  ring

theorem exact_renormalized_area {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Tendsto (physicalCut m u p) (𝓝[>] (0:ℝ)) (𝓝 (excessArea m u p-1)) := by
  have I : IntegrableOn (excessDensity m u p) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (excess_cont s hm).integrableOn_Icc
  have T := (intervalIntegral.continuousOn_primitive_interval_left I) 0 left_mem_uIcc
  have U : uIcc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := by
    rw [uIcc_of_le zero_le_one]
    exact mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self
  have L := T.mono_of_mem_nhdsWithin U
  have B := (L.tendsto.sub_const 1).sub (fixed_perimeter_vanishes s hm)
  rw [sub_zero] at B
  apply B.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with e he
  exact (exact_cutoff s hm he).symm

#print axioms excess_positive
#print axioms fixed_perimeter_cubic
#print axioms exact_renormalized_area
end AdS4CFT3.DiskThermal.BlackBrane
