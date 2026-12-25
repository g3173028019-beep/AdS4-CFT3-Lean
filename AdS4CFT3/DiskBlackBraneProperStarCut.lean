import AdS4CFT3.DiskBlackBraneOffShellUV
import AdS4CFT3.DiskBlackBraneStarMinimum

/-!
# Proper-height renormalization for nonsymmetric disk competitors

The physical reference counterterm is the boundary perimeter element
divided by the cutoff depth. At t=e this gives exp(−u(e))/e per
azimuth. Finite meridional energy forces its difference from 1/e to
vanish without solving the field equations. A cutoff at the same
physical z for all azimuths will therefore reproduce the star-area
comparison once the angular integration is justified.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem graph_height_cont_uv {m : ℝ} {v r : ℝ→ℝ} (V : ExteriorGraph m v r) :
    Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have I : Icc (0:ℝ) 1∈𝓝[>] (0:ℝ) := mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self
  have C := V.continuous 0 (show (0:ℝ)∈Icc 0 1 by norm_num)
  simpa only [V.anchored] using (C.mono_of_mem_nhdsWithin I).tendsto

theorem graph_counterterm_uv {m : ℝ} {v r : ℝ→ℝ} (hm : 0≤m) (V : ExteriorGraph m v r) :
    Tendsto (fun t=>(exp (-v t)-1)/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have A := (graph_height_cont_uv V).abs
  rw [abs_zero] at A
  have H := (graph_uv_height hm V).abs.const_mul 2
  rw [abs_zero,mul_zero] at H
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ H
  filter_upwards [A.eventually_lt_const zero_lt_one,self_mem_nhdsWithin] with t bound tp
  have tb : 0<t := tp
  have K := Real.abs_exp_sub_one_le (x:=-v t) (by simpa using bound.le)
  rw [Real.norm_eq_abs,abs_div,abs_div,abs_of_pos tb]
  calc
    |exp (-v t)-1|/t ≤ (2*|v t|)/t := div_le_div_of_nonneg_right (by simpa using K) tb.le
    _ = 2*(|v t|/t) := by ring

def fullRadialDensity (m : ℝ) (v r h : ℝ→ℝ) (t : ℝ) :=
  sqrt (polarGram t (load m t (v t)) (r t) (h t))/t^2

def rayCountertermCut (m : ℝ) (v r h : ℝ→ℝ) (e : ℝ) :=
  (∫t in e..1, fullRadialDensity m v r h t)-exp (-v e)/e

theorem integrated_vacuum_slice {e : ℝ} (he : e∈Ioo (0:ℝ) 1) :
    (∫t in e..1,1/t^2)=1/e-1 := by
  have V : IntervalIntegrable (fun t:ℝ=>1/t^2) volume e 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le he.2.le]
    exact continuousOn_const.div (continuousOn_id.pow 2) (fun t h=>pow_ne_zero 2 (he.1.trans_le h.1).ne')
  have C : ContinuousOn (fun t:ℝ=> -1/t) (Icc e 1) :=
    continuousOn_const.div continuousOn_id (fun t h=>(he.1.trans_le h.1).ne')
  have d (t : ℝ) (h : t∈Ioo e 1) : HasDerivAt (fun x:ℝ=> -1/x) (1/t^2) t := by
    apply ((hasDerivAt_const t (-1:ℝ)).fun_div (hasDerivAt_id' t) (he.1.trans h.1).ne').congr_deriv; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.2.le C d V]; ring

theorem rayCut_decompose {m e : ℝ} {v r h : ℝ→ℝ} (he : e∈Ioo (0:ℝ) 1)
    (J : IntervalIntegrable (polarExcess m v r h) volume 0 1) :
    rayCountertermCut m v r h e=(∫t in e..1,polarExcess m v r h t)-1-(exp (-v e)-1)/e := by
  have I := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp J
  have E := (intervalIntegrable_iff_integrableOn_Icc_of_le he.2.le).mpr (I.mono_set (Icc_subset_Icc_left he.1.le))
  have V : IntervalIntegrable (fun t:ℝ=>1/t^2) volume e 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le he.2.le]
    exact continuousOn_const.div (continuousOn_id.pow 2) (fun t h=>pow_ne_zero 2 (he.1.trans_le h.1).ne')
  have split : fullRadialDensity m v r h=(fun t=>polarExcess m v r h t+1/t^2) := by
    funext t; unfold fullRadialDensity polarExcess; ring
  unfold rayCountertermCut; rw [split,intervalIntegral.integral_add E V,integrated_vacuum_slice he]; ring

theorem rayCut_limit {m : ℝ} {v r h : ℝ→ℝ} (hm : 0≤m) (V : ExteriorGraph m v r)
    (J : IntervalIntegrable (polarExcess m v r h) volume 0 1) :
    Tendsto (rayCountertermCut m v r h) (𝓝[>] (0:ℝ)) (𝓝 ((∫t in (0:ℝ)..1,polarExcess m v r h t)-1)) := by
  have I : IntegrableOn (polarExcess m v r h) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp J
  have C := (intervalIntegral.continuousOn_primitive_interval_left I) 0 left_mem_uIcc
  have inside : uIcc (0:ℝ) 1∈𝓝[>] (0:ℝ) := by
    rw [uIcc_of_le zero_le_one]; exact mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self
  have A := (((C.mono_of_mem_nhdsWithin inside).tendsto.sub_const 1).sub (graph_counterterm_uv hm V))
  rw [sub_zero] at A; apply A.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he; exact (rayCut_decompose he J).symm

theorem cut_angular_nonnegative {m φ : ℝ} (hm : 0≤m) {u p h : ℝ→ℝ→ℝ} (T : AzimuthalGraph m u p h)
    (hφ : φ∈Icc 0 (2*π)) :
    0≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] polarExcess m (u φ) (p φ) (h φ) := by
  rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply (ae_restrict_mem measurableSet_Ioo).mono
  intro t ht; exact (graph_density_nonneg hm (T.meridian φ hφ) ht).trans (polar_excess_ge ht ((T.meridian _ hφ).exterior _ ht))

theorem cut_uniform_domination {m φ e : ℝ} (hm : 0≤m) {u p h : ℝ→ℝ→ℝ} (T : AzimuthalGraph m u p h)
    (hφ : φ∈Icc 0 (2*π)) (ep : 0<e) (es : e≤1/2) (ub : |u φ e|≤1) :
    |rayCountertermCut m (u φ) (p φ) (h φ) e|≤5*(1+azimuthArea m u p h φ) := by
  have he : e∈Ioo (0:ℝ) 1 := ⟨ep,by linarith⟩
  have B := T.meridian φ hφ
  have J := T.finiteRay φ hφ
  let F := polarExcess m (u φ) (p φ) (h φ)
  have P := cut_angular_nonnegative hm T hφ
  have total (a b : ℝ) (ha : 0≤a) (ab : a≤b) (hb : b≤1) :
      (∫t in a..b, F t)≤azimuthArea m u p h φ := intervalIntegral.integral_mono_interval ha ab hb P J
  have lower (a b : ℝ) (ha : 0≤a) (ab : a≤b) (hb : b≤1) : 0≤∫t in a..b, F t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (f:=fun _=>0) ab intervalIntegrable_const
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ab).mpr
        (((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp J).mono_set (Icc_subset_Icc ha hb))) (fun x hx=>?_) |>.trans'
      (by simp)
    have ht : x∈Ioo (0:ℝ) 1 := ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩
    exact (graph_density_nonneg hm B ht).trans (polar_excess_ge ht (B.exterior x ht))
  have sub : partialArea m (u φ) (p φ) e≤∫t in (0:ℝ)..e,F t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo ep.le
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ep.le).mpr (B.finite.mono_set (Icc_subset_Icc_right he.2.le))
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ep.le).mpr
        (((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp J).mono_set (Icc_subset_Icc_right he.2.le))
    · intro t ht; exact polar_excess_ge ⟨ht.1,ht.2.trans he.2⟩ (B.exterior t ⟨ht.1,ht.2.trans he.2⟩)
  have H := graph_height_bound hm B ep es
  have K := Real.abs_exp_sub_one_le (x:=-u φ e) (by simpa using ub)
  rw [abs_neg] at K
  have N : |(exp (-u φ e)-1)/e| ≤ 2*|u φ e/e| := by
    rw [abs_div,abs_div,abs_of_pos ep]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right K ep.le
  have low := lower e 1 ep.le he.2.le le_rfl
  have hi := total e 1 ep.le he.2.le le_rfl
  have up := sub.trans (total 0 e le_rfl ep.le he.2.le)
  have nz := (lower 0 1 le_rfl zero_le_one le_rfl)
  rw [rayCut_decompose he J]
  change |(∫t in e..1,F t)-1-(exp (-u φ e)-1)/e|≤_
  apply abs_le.mpr
  have right := le_abs_self ((exp (-u φ e)-1)/e)
  have left := neg_le_abs ((exp (-u φ e)-1)/e)
  constructor <;> linarith

#print axioms rayCut_limit
#print axioms cut_uniform_domination
end AdS4CFT3.DiskThermal.BlackBrane
