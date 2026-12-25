import AdS4CFT3.DiskQESAngularInfiniteWeightedGradient

/-!
# True radial weak boundary work vanishes on the full physical chart

For a graph with globally bounded true weighted quadratic
density, the linear radial current is bounded by sqrt p
 times sqrt(2B). Any physical test with genuine cubic UV
anchoring therefore has uniformly vanishing radial boundary
work at the rim and at the degenerate regular axis. The
angular integral of that current work tends to zero at
both endpoints, independent of modal truncations. This is
an actual boundary control for extending the infinite
Jacobi identity to general periodic physical test graphs.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def radialWeakBoundaryWork (h g : ℝ→ℝ→ℝ) (t : ℝ) :=∫φ in (0:ℝ)..2*π,linearRadial h t φ*g t φ

theorem bounded_quad_linear_radial_current {h : ℝ→ℝ→ℝ} {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    |linearRadial h t φ|≤sqrt (radialWeight t)*sqrt (2*B) := by
  have P:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
  have W:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
  have Q:=D (t,φ) T
  change (radialWeight t*(graphRadial h t φ)^2+angularWeight t*(graphAngular h t φ)^2)/2≤B at Q
  have E:radialWeight t*(graphRadial h t φ)^2≤2*B:=by nlinarith only [Q,mul_nonneg W (sq_nonneg (graphAngular h t φ))]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  unfold linearRadial
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt P,sq_sqrt (by positivity : 0≤2*B)]
  convert mul_le_mul_of_nonneg_left E P using 1 <;>ring

theorem radial_boundary_work_bound {h g : ℝ→ℝ→ℝ} {B K : ℝ} (B0 : 0≤B) (K0 : 0≤K)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (G : ∀t∈Icc (0:ℝ) 1,∀φ,|g t φ|≤K*t^3) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    |radialWeakBoundaryWork h g t|≤2*π*(sqrt (radialWeight t)*sqrt (2*B)*(K*t^3)) := by
  unfold radialWeakBoundaryWork
  rw [←Real.norm_eq_abs]
  have E:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π)
    (f:=fun φ=>linearRadial h t φ*g t φ) (C:=sqrt (radialWeight t)*sqrt (2*B)*(K*t^3)) (fun φ _=>by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (bounded_quad_linear_radial_current B0 D T φ) (G t (Ioo_subset_Icc_self T) φ) (abs_nonneg _) (by positivity))
  rw [sub_zero,abs_of_nonneg (by positivity : 0≤2*π)] at E
  exact E.trans_eq (mul_comm _ _)

theorem radial_boundary_weight_exact {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    sqrt (radialWeight t)*t^3=sqrt (1-t^2)*t^2 := by
  unfold radialWeight ang
  rw [sqrt_div (Renyi.Disk.gap T.1.le T.2).le,sqrt_sq T.1.le]
  field_simp [T.1.ne']

theorem physical_radial_boundary_work_zero {h g : ℝ→ℝ→ℝ} {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (G : PhysicalFiniteGraph g):
    Tendsto (radialWeakBoundaryWork h g) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (radialWeakBoundaryWork h g) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  obtain ⟨K,K0,A⟩:=G.uvCubic
  let f:=fun t:ℝ=>2*π*sqrt (2*B)*K*sqrt (1-t^2)*t^2
  have C:Continuous f:=by unfold f;fun_prop
  have V:∀t∈Ioo (0:ℝ) 1,‖radialWeakBoundaryWork h g t‖≤f t:=by
    intro t T;rw [Real.norm_eq_abs]
    have E:=radial_boundary_work_bound B0 K0 D A T
    calc
      _≤2*π*(sqrt (radialWeight t)*sqrt (2*B)*(K*t^3)):=E
      _=2*π*sqrt (2*B)*K*(sqrt (radialWeight t)*t^3):=by ring
      _=f t:=by rw [radial_boundary_weight_exact T];unfold f;ring
  have C0:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)):=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [f] using E
  have C1:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have E:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (f 1)):=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [f] using E
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ C0
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T;exact V t T
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ C1
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T;exact V t T

#print axioms physical_radial_boundary_work_zero
end AdS4CFT3.DiskQES.Angular
