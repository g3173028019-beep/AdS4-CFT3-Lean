import AdS4CFT3.DiskBlackBraneBoundaryFlux
import Mathlib.Analysis.Calculus.LHopital

/-!
# UV normalizable shape coefficient from the bulk

We assume neither a boundary series nor bounded slope there. The exact
Legendre momentum cone and the convergent cap-to-boundary mass response
imply the normalization of the first normalizable shape coefficient.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane
local notation "UV" => 𝓝[>] (0:ℝ)

theorem uv_id : Tendsto (fun t:ℝ=>t) UV (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem uv_height {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    Tendsto u UV (𝓝 0) := by
  have h := s.continuous 0 (show (0:ℝ)∈Icc 0 1 by norm_num)
  have l := h.mono_of_mem_nhdsWithin (mem_of_superset
    (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Icc_self)
  simpa only [s.anchored] using l.tendsto

theorem uv_load {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    Tendsto (fun t=>load m t (u t)) UV (𝓝 0) := by
  have h := (path_load_full s) 0 (show (0:ℝ)∈Icc 0 1 by norm_num)
  have T := h.mono_of_mem_nhdsWithin (mem_of_superset
    (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Icc_self)
  simpa [load] using T.tendsto

theorem uv_ang : Tendsto ang UV (𝓝 1) := by
  have T : Tendsto ang UV (𝓝 (ang 0)) := (path_ang_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [ang] using T

theorem uv_taper {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    Tendsto (fun t=>taper t (load m t (u t))) UV (𝓝 1) := by
  simpa [taper] using (tendsto_const_nhds (x:=(1:ℝ))).sub (uv_ang.mul (uv_load s))

theorem uv_A {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    Tendsto (fun t=>coeffA t (load m t (u t))) UV (𝓝 1) := by
  have H := (uv_ang.mul (uv_taper s)).div
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (uv_load s)) (by norm_num)
  change Tendsto (fun t => coeffA t (load m t (u t))) UV (𝓝 ((1*1)/(1-0))) at H
  simpa using H

theorem legendre_recoverGram {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1) (p : ℝ) :
    gram t k p = (ang t/(1-k))/(coeffA t k-(t^2*momentum t k p)^2) := by
  rw [momentum_gap ht hk p]
  field_simp [(ang_pos ht).ne',(sub_pos.mpr hk).ne',(gram_pos ht hk p).ne']

theorem uv_gram {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m) :
    Tendsto (fun t=>gram t (load m t (u t)) (p t)) UV (𝓝 1) := by
  have P := radialFlux_boundary_limit s hm
  have E := (uv_id.pow 2).mul P
  have D := (uv_A s).sub (E.pow 2)
  have L := uv_ang.div ((tendsto_const_nhds (x:=(1:ℝ))).sub (uv_load s)) (by norm_num)
  have T := L.div D (by norm_num)
  simp only [zero_pow (by decide : 2≠0), zero_mul,sub_zero,div_one] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  exact (legendre_recoverGram ht (s.exterior t ⟨ht.1,ht.2.le⟩) (p t)).symm

theorem uv_B_scaled_four {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    Tendsto (fun t=>coeffB t (load m t (u t))/t^4) UV (𝓝 m) := by
  have X := (continuous_exp.tendsto (3*0)).comp ((uv_height s).const_mul 3)
  have L := ((uv_ang.const_mul m).mul X).div
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (uv_load s)) (by norm_num)
  simp only [mul_zero,exp_zero,mul_one,sub_zero,div_one] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  unfold coeffB load
  change m * ang t * exp (3*u t) / (1-m*exp (3*u t)*t^3) = _
  field_simp [ht.1.ne', (sub_pos.mpr (s.exterior t ⟨ht.1,ht.2.le⟩)).ne'] <;> ring

theorem uv_B_scaled_two {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    Tendsto (fun t=>coeffB t (load m t (u t))/t^2) UV (𝓝 0) := by
  have L := (uv_B_scaled_four s).mul (uv_id.pow 2)
  simp only [zero_pow (by decide : 2≠0),mul_zero] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  field_simp [ht.1.ne'] <;> ring

theorem legendre_scaledSlope {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1) (p : ℝ) :
    p/t^2 = (momentum t k p * sqrt (gram t k p)-coeffB t k/t^2)/coeffA t k := by
  unfold momentum
  field_simp [ht.1.ne', (sqrt_pos.mpr (gram_pos ht hk p)).ne',(coeffA_pos ht hk).ne'] <;> ring

theorem uv_scaledSlope {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m) :
    Tendsto (fun t=>p t/t^2) UV (𝓝 (boundaryMomentum m u p)) := by
  have G := (continuous_sqrt.tendsto 1).comp (uv_gram s hm)
  have T := (((radialFlux_boundary_limit s hm).mul G).sub (uv_B_scaled_two s)).div
    (uv_A s) (by norm_num)
  simp only [sqrt_one,mul_one,sub_zero,div_one] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  exact (legendre_scaledSlope ht (s.exterior t ⟨ht.1,ht.2.le⟩) (p t)).symm

theorem uv_slope {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m) :
    Tendsto p UV (𝓝 0) := by
  have L := (uv_scaledSlope s hm).mul (uv_id.pow 2)
  simp only [zero_pow (by decide : 2≠0),mul_zero] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  field_simp [ht.1.ne']

/-- A genuine UV limit for the actual classical extremal, not a
formal boundary-series coefficient supplied as part of its data. -/
theorem uv_shape_cubic {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m) :
    Tendsto (fun t=>u t/t^3) UV (𝓝 (-m*sensitivity m u p)) := by
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=p) (g':=fun t:ℝ=>3*t^2)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    exact s.tangent t ht
  · exact Eventually.of_forall fun t => by
      convert (hasDerivAt_id' t).fun_pow 3 using 1 <;> norm_num
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ht.1.ne')
  · exact uv_height s
  · simpa using uv_id.pow 3
  · have L := (uv_scaledSlope s hm).div_const 3
    have E : boundaryMomentum m u p / 3 = -m*sensitivity m u p := by
      unfold boundaryMomentum; ring
    rw [E] at L
    apply L.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    field_simp [ht.1.ne'] <;> ring

#print axioms uv_gram
#print axioms uv_scaledSlope
#print axioms uv_shape_cubic
end AdS4CFT3.DiskThermal.BlackBrane
