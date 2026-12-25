import AdS4CFT3.DiskBlackBraneFreeMinimum

/-!
# Finite disk area forces the correct physical UV anchoring rate

A competitor with only finite subtracted area cannot cheat the physical
counterterm by shifting the boundary logarithmic height linearly in t.
The exact Gram tensor contains a positive multiple of p². Its square
root controls |p| by t(1+subtracted density); integration from the
anchor yields u(t)/t→0. No UV Taylor expansion, prescribed UV slope
or Euler–Lagrange equation is required of the competitor.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem graph_density_nonneg {m t : ℝ} {v r : ℝ→ℝ} (hm : 0≤m) (V : ExteriorGraph m v r)
    (ht : t∈Ioo (0:ℝ) 1) : 0≤excessDensity m v r t := by
  have K : 0≤load m t (v t) := mul_nonneg (mul_nonneg hm (exp_pos _).le) (pow_nonneg ht.1.le _)
  have G := gram_ge_one ht (V.exterior t ht) K (r t)
  have A : 1≤sqrt (gram t (load m t (v t)) (r t)) := by simpa only [sqrt_one] using sqrt_le_sqrt G
  exact div_nonneg (sub_nonneg.mpr A) (sq_nonneg _)

theorem graph_density_controls_slope {m t : ℝ} {v r : ℝ→ℝ} (hm : 0≤m) (V : ExteriorGraph m v r)
    (ht : t∈Ioo (0:ℝ) 1) (cut : t≤1/2) : |r t|≤2*t*(1+excessDensity m v r t) := by
  let f := excessDensity m v r t
  let k := load m t (v t)
  have f0 : 0≤f := graph_density_nonneg hm V ht
  have k0 : 0≤k := mul_nonneg (mul_nonneg hm (exp_pos _).le) (pow_nonneg ht.1.le _)
  have ext : k<1 := V.exterior t ht
  have id : sqrt (gram t k (r t))=1+t^2*f := by
    unfold f excessDensity k; field_simp [ht.1.ne'] <;> ring
  have Q := sq_sqrt (gram_pos ht ext (r t)).le
  rw [id,gram_vacuum_plus ext] at Q
  have extra : 0≤ang t*k*(1+t*r t)^2/(1-k) :=
    div_nonneg (mul_nonneg (mul_nonneg (ang_pos ht).le k0) (sq_nonneg _)) (sub_pos.mpr ext).le
  have af : 1/2≤ang t := by unfold ang; nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr cut)]
  have base : (r t)^2≤2*(2*t^2*f+t^4*f^2) := by
    nlinarith only [Q,extra,mul_nonneg (sub_nonneg.mpr af) (sq_nonneg (r t))]
  have t4 : t^4≤t^2 := by
    have z := pow_le_one₀ ht.1.le ht.2.le (n:=2)
    nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr z)]
  change |r t|≤2*t*(1+f)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) ht.1.le) (by linarith only [f0]))).mp
  rw [sq_abs]
  calc
    (r t)^2 ≤ 2*(2*t^2*f+t^4*f^2) := base
    _ ≤ 2*(2*t^2*f+t^2*f^2) := by gcongr
    _ ≤ (2*t*(1+f))^2 := by
      nlinarith only [sq_nonneg t, mul_nonneg (sq_nonneg t) f0, mul_nonneg (sq_nonneg t) (sq_nonneg f)]

theorem graph_height_bound {m t : ℝ} {v r : ℝ→ℝ} (hm : 0≤m) (V : ExteriorGraph m v r)
    (tp : 0<t) (cut : t≤1/2) : |v t/t|≤2*(t+partialArea m v r t) := by
  let F := excessDensity m v r
  let B (y : ℝ) := 2*t*(y+partialArea m v r y)
  have t1 : t≤1 := by linarith
  have sub : Icc (0:ℝ) t⊆Icc 0 1 := Icc_subset_Icc_right t1
  have bound (y : ℝ) (hy : y∈Ioo (0:ℝ) t) : |r y|≤2*t*(1+F y) := by
    have inside : y∈Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans_le t1⟩
    exact (graph_density_controls_slope hm V inside (hy.2.le.trans cut)).trans (by
      have f0 : 0≤F y := graph_density_nonneg hm V inside; gcongr; exact hy.2.le)
  have compare (s : ℝ) (Hs : ∀y∈Ioo (0:ℝ) t, s*r y≤2*t*(1+F y)) : s*v t≤B t := by
    let W (y : ℝ) := B y-s*v y
    have C : ContinuousOn W (Icc (0:ℝ) t) :=
      ((continuousOn_const.mul (continuousOn_id.add ((graph_primitive_cont V).mono sub))).sub
        (continuousOn_const.mul (V.continuous.mono sub)))
    have D (y : ℝ) (hy : y∈Ioo (0:ℝ) t) : HasDerivAt W (2*t*(1+F y)-s*r y) y := by
      have i : y∈Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans_le t1⟩
      exact ((((hasDerivAt_id' y).fun_add (graph_primitive_d V i)).const_mul (2*t)).fun_sub ((V.tangent y i).const_mul s))
    have M : MonotoneOn W (Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) C
      (fun x h=>(D x (by rwa [interior_Icc] at h)).differentiableAt.differentiableWithinAt)
      (fun x h=>by have i : x∈Ioo (0:ℝ) t := by rwa [interior_Icc] at h
                   rw [(D x i).deriv]; exact sub_nonneg.mpr (Hs x i))
    have H := M ⟨le_rfl,tp.le⟩ ⟨tp.le,le_rfl⟩ tp.le
    have z : W 0=0 := by simp [W,B,partialArea,V.anchored]
    rw [z] at H; exact sub_nonneg.mp H
  have pos := compare 1 (fun y h=>by simpa only [one_mul] using (le_abs_self (r y)).trans (bound y h))
  have neg := compare (-1) (fun y h=>by simpa only [neg_one_mul] using (neg_le_abs (r y)).trans (bound y h))
  rw [abs_div,abs_of_pos tp,div_le_iff₀ tp]
  apply abs_le.mpr
  unfold B at pos neg
  constructor <;> linarith only [pos,neg,show 2*t*(t+partialArea m v r t)=2*(t+partialArea m v r t)*t by ring]

theorem graph_uv_height {m : ℝ} {v r : ℝ→ℝ} (hm : 0≤m) (V : ExteriorGraph m v r) :
    Tendsto (fun t=>v t/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have C := (graph_primitive_cont V) 0 (show (0:ℝ)∈Icc 0 1 by norm_num)
  have I : Icc (0:ℝ) 1∈𝓝[>] (0:ℝ) := mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self
  have A := (C.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr I)))
  have L := (uv_id.add A).const_mul 2
  simp only [partialArea,intervalIntegral.integral_same,add_zero,mul_zero] at L
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ L
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with t ht
  exact graph_height_bound hm V ht.1 ht.2.le

#print axioms graph_uv_height
end AdS4CFT3.DiskThermal.BlackBrane
