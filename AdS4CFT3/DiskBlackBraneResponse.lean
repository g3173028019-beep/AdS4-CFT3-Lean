import AdS4CFT3.DiskBlackBraneNoFold
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonperturbative mass response of the thermal disk

At fixed graph, vary the *physical* blackening (1-m e^{3u}t^3).
The explicit sensitivity is nonnegative, strictly positive away from
the ends on any smooth extremal. Its possible UV singularity cancels
without assuming a Fefferman–Graham coefficient for the surface.
The warp force of the Euler equation is exactly three times mass
times this sensitivity. Here and below this partial variation is not
identified with an on-shell family derivative without controlling
the variation of the graph and its endpoints.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def massResponse (m t u p : ℝ) : ℝ :=
  t*exp (3*u)*ang t*(1+t*p)^2/
    (2*(1-load m t u)^2*sqrt (gram t (load m t u) p))

def probeResponse (m : ℝ) (u p : ℝ → ℝ) (t : ℝ) : ℝ :=
  massResponse m t (u t) (p t)

theorem gram_mass_deriv {m t u : ℝ} (ex : load m t u < 1) (p : ℝ) :
    HasDerivAt (fun x => gram t (load x t u) p)
      (ang t*(1+t*p)^2*exp (3*u)*t^3/(1-load m t u)^2) m := by
  have h : HasDerivAt (fun x => load x t u) (exp (3*u)*t^3) m := by
    apply (((hasDerivAt_id' m).mul_const (exp (3*u))).mul_const (t^3)).congr_deriv
    ring
  apply (((hasDerivAt_const m (ang t*(1+t*p)^2)).fun_div
    (h.const_sub 1) (sub_pos.mpr ex).ne').add_const ((ang t*p-t)^2)).congr_deriv
  ring

theorem lagrangian_mass_deriv {m t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hk : load m t u < 1) (p : ℝ) :
    HasDerivAt (fun x => lagrangian t (load x t u) p) (massResponse m t u p) m := by
  apply (((gram_mass_deriv hk p).sqrt (gram_pos ht hk p).ne').div_const (t^2)).congr_deriv
  unfold massResponse
  field_simp [ht.1.ne', (sub_pos.mpr hk).ne', (sqrt_pos.mpr (gram_pos ht hk p)).ne'] <;> ring

theorem force_ward {m t u p : ℝ} (ht : t ≠ 0) :
    force t (load m t u) p = 3*m*massResponse m t u p := by
  unfold force massResponse
  conv_lhs => arg 1; unfold load
  by_cases h : (1-load m t u)^2 * sqrt (gram t (load m t u) p)=0
  · rw [mul_eq_zero] at h
    rcases h with h | h <;> simp [h]
  · have nz := mul_ne_zero_iff.mp h
    field_simp [ht,nz.1,nz.2] <;> ring

theorem gram_vacuum_plus {t k : ℝ} (hk : k < 1) (p : ℝ) :
    gram t k p = 1+ang t*p^2+ang t*k*(1+t*p)^2/(1-k) := by
  unfold gram ang
  field_simp [(sub_pos.mpr hk).ne'] <;> ring

theorem gram_ge_one {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1)
    (k0 : 0 ≤ k) (p : ℝ) : 1 ≤ gram t k p := by
  rw [gram_vacuum_plus hk]
  have a := (ang_pos ht).le
  have f := (sub_pos.mpr hk).le
  have X : 0 ≤ ang t*k*(1+t*p)^2/(1-k) := by positivity
  linarith [mul_nonneg a (sq_nonneg p)]

theorem path_load_full {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    ContinuousOn (fun t=>load m t (u t)) (Icc 0 1) := by
  have cu := s.continuous
  unfold load
  fun_prop

/-- Exterior compactness gives an actual gap to the horizon even when
the boundary slope was not assumed continuous. -/
theorem positive_clearance {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    ∃ δ:ℝ, 0<δ ∧ ∀ t ∈ Icc (0:ℝ) 1, δ ≤ 1-load m t (u t) := by
  let g := fun t => 1-load m t (u t)
  have C : ContinuousOn g (Icc 0 1) := continuousOn_const.sub (path_load_full s)
  obtain ⟨x,hx,lo⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) C
  refine ⟨g x,?_,fun t ht => lo ht⟩
  rcases eq_or_lt_of_le hx.1 with z | pos
  · subst x; simp [g,load]
  · exact sub_pos.mpr (s.exterior x ⟨pos,hx.2⟩)

theorem slope_nonpos {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : p t ≤ 0 := by
  apply (slope_barrier s hm ht).trans
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) (exp_pos _).le) (by positivity)

theorem graph_nonpos {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : u t ≤ 0 := by
  have H := exp_depth_bound s hm ht
  have pos : 0 ≤ (3*m/5)*t^5 := by have := ht.1; positivity
  have : exp 0 ≤ exp (-(3*u t)) := by rw [exp_zero]; linarith
  have := exp_le_exp.mp this
  linarith

theorem probeResponse_pos {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < probeResponse m u p t := by
  have hi : 0<1+t*p t := incline_pos s ⟨ht.1,ht.2.le⟩
  have hk := s.exterior t ⟨ht.1,ht.2.le⟩
  exact div_pos (mul_pos (mul_pos (mul_pos ht.1 (exp_pos _)) (ang_pos ht)) (sq_pos_of_pos hi))
    (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hk))) (sqrt_pos.mpr (gram_pos ht hk _)))

/-- Uniform integrable UV control; no input on the rate of boundary
decay of `p`. Follows from canonical momentum, no-fold, and subhorizon
compactness of the regular solution. -/
theorem response_majorant {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m)
    {δ : ℝ} (d0 : 0<δ) (D : ∀ t ∈ Icc (0:ℝ) 1, δ ≤ 1-load m t (u t))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ probeResponse m u p t ∧ probeResponse m u p t ≤ t/(2*δ^2) := by
  rcases eq_or_lt_of_le ht.1 with z | t0
  · subst t; simp [probeResponse,massResponse]
  rcases lt_or_eq_of_le ht.2 with t1 | z
  case inr =>
    subst t
    simp only [probeResponse,massResponse,ang,one_pow,sub_self,mul_zero,zero_mul,zero_div]
    exact ⟨le_rfl,by positivity⟩
  have hi : t ∈ Ioo (0:ℝ) 1 := ⟨t0,t1⟩
  have ex := s.exterior t ⟨t0,t1.le⟩
  have N := (probeResponse_pos s hi).le
  refine ⟨N,?_⟩
  have E : exp (3*u t) ≤ 1 := by
    rw [←Real.exp_zero]; apply exp_le_exp.mpr; linarith [graph_nonpos s hm ht]
  have ac : ang t ≤ 1 := by unfold ang; linarith [sq_nonneg t]
  have i0 : 0 ≤ 1+t*p t := (incline_pos s ⟨t0,t1.le⟩).le
  have i1 : 1+t*p t ≤ 1 := by linarith [mul_nonpos_of_nonneg_of_nonpos t0.le (slope_nonpos s hm hi)]
  have i2 : (1+t*p t)^2 ≤ 1 := pow_le_one₀ i0 i1
  have N1 := mul_le_mul_of_nonneg_left E t0.le
  have N2 := mul_le_mul N1 ac (ang_pos hi).le (by simpa using t0.le)
  have N3 := mul_le_mul N2 i2 (sq_nonneg _) (by simpa using t0.le)
  simp only [mul_one] at N3
  have gu := gram_ge_one hi ex (load_nonneg hm t0.le _) (p t)
  have S : 1 ≤ sqrt (gram t (load m t (u t)) (p t)) := by
    simpa using Real.sqrt_le_sqrt gu
  have D1 : δ^2 ≤ (1-load m t (u t))^2 := by
    exact pow_le_pow_left₀ d0.le (D t ht) 2
  have D2 := mul_le_mul_of_nonneg_left D1 (by norm_num : (0:ℝ) ≤ 2)
  have D3 := mul_le_mul D2 S (zero_le_one) (by positivity)
  simp only [mul_one] at D3
  exact div_le_div₀ t0.le N3 (by positivity : (0:ℝ)<2*δ^2) D3

theorem response_cont_off_boundary {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    ContinuousOn (probeResponse m u p) (Ioc 0 1) := by
  have du := s.continuous.mono Ioc_subset_Icc_self
  have k := path_load_cont s
  have d : ContinuousOn (fun t => 1-load m t (u t)) (Ioc 0 1) := continuousOn_const.sub k
  have N : ContinuousOn (fun t=>t*exp (3*u t)*ang t*(1+t*p t)^2) (Ioc 0 1) :=
    (((continuousOn_id.mul (continuous_exp.comp_continuousOn (continuousOn_const.mul du))).mul
      path_ang_cont.continuousOn).mul ((continuousOn_const.add (continuousOn_id.mul s.regular)).pow 2))
  apply N.div
  · exact (continuousOn_const.mul (d.pow 2)).mul (continuous_sqrt.comp_continuousOn (path_gram_cont s))
  · intro t ht
    exact (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr (s.exterior t ht))))
      (sqrt_pos.mpr (path_gram_pos s ht))).ne'

theorem response_cont {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m) :
    ContinuousOn (probeResponse m u p) (Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with z|t0
  · subst t
    obtain ⟨δ,dpos,D⟩ := positive_clearance s
    change Tendsto _ _ (𝓝 (probeResponse m u p 0))
    have zresp : probeResponse m u p 0=0 := by simp [probeResponse,massResponse]
    rw [zresp]
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (response_majorant s hm dpos D ht).1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (response_majorant s hm dpos D ht).2
    · simpa using ((continuous_id.div_const (2*δ^2)).continuousAt
        (x:=(0:ℝ))).continuousWithinAt (s:=Icc 0 1) |>.tendsto
  · apply ((response_cont_off_boundary s) t ⟨t0,ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds t0).filter_mono
      (nhdsWithin_le_nhds (s:=Icc 0 1))] with y hy y0
    exact ⟨y0,hy.2⟩

#print axioms lagrangian_mass_deriv
#print axioms force_ward
#print axioms response_majorant
#print axioms response_cont
end AdS4CFT3.DiskThermal.BlackBrane
