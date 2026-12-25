import AdS4CFT3.DiskQESAngularActualUniformFourierHeight
import AdS4CFT3.DiskQESAngularPhysicalFourierEntropyLimit

/-!
# Uniform reconstructed Fourier height is the actual weak L² height
Uniform convergence on the physical chart implies genuine
L² convergence of the same measured height representatives
on the finite physical product measure. The existing
canonical periodic weak height operator is continuous in
the true gradient norm. Thus the continuous bounded
Fourier height of an angular-regular source is the actual
weak height a.e., not a separately postulated height.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem actual_uniform_height_chart_memLp {h : ℝ×ℝ→ℝ} (M : Measurable h)
    {C : ℝ} (H : ∀t∈Icc (0:ℝ) 1,∀φ,|h (t,φ)|≤C*t*sqrt t):
    MemLp h 2 diskMeasure := by
  refine MemLp.of_bound M.aestronglyMeasurable (|C|) ?_
  filter_upwards [ae_actual_depth] with x X
  rw [Real.norm_eq_abs]
  have B:=H x.1 (Ioo_subset_Icc_self X) x.2
  have S:sqrt x.1≤1:=by simpa using sqrt_le_sqrt X.2.le
  have H0:0≤C:=by
    have A:=H 1 ⟨zero_le_one,le_rfl⟩ 0
    simpa using (abs_nonneg (h (1,0))).trans A
  have P:x.1*sqrt x.1≤1:=by
    simpa using mul_le_mul X.2.le S (sqrt_nonneg _) (by norm_num : (0:ℝ)≤1)
  rw [abs_of_nonneg H0]
  exact B.trans (by nlinarith only [mul_le_mul_of_nonneg_left P H0])

theorem actual_physical_uniform_height_L2_limit {ι : Type*} {l : Filter ι}
    {g : ι→ℝ→ℝ→ℝ} (G : ∀i,PhysicalFiniteGraph (g i)) {h : ℝ×ℝ→ℝ}
    (H : MemLp h 2 diskMeasure)
    (U : TendstoUniformlyOn (fun i=>measuredGraphHeight (g i)) h l infinitePhysicalChart):
    Tendsto (fun i=>diskPhysicalHeightL2 (G i)) l (𝓝 (H.toLp h)) := by
  rw [Metric.tendsto_nhds]
  intro ε E
  let C:ℝ:=(measureUnivNNReal diskMeasure : ℝ)^((2:ℝ≥0∞).toReal⁻¹)
  have C0:0≤C:=by unfold C;positivity
  let δ:=ε/(C+1)
  have D:0<δ:=div_pos E (by positivity)
  have T:C*δ<ε:=by
    dsimp [δ]
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity : 0<C+1)]
    nlinarith only [E]
  rw [Metric.tendstoUniformlyOn_iff] at U
  filter_upwards [U δ D] with i I
  have AEA:∀ᵐx ∂diskMeasure,‖(diskPhysicalHeightL2 (G i)-H.toLp h) x‖≤δ:=by
    filter_upwards [Lp.coeFn_sub (diskPhysicalHeightL2 (G i)) (H.toLp h),
      (physical_graph_height_memLp (G i)).coeFn_toLp,H.coeFn_toLp,ae_actual_depth] with x A B C X
    rw [A]
    change ‖((physical_graph_height_memLp (G i)).toLp (measuredGraphHeight (g i))) x-(H.toLp h) x‖≤δ
    rw [B,C]
    have X0:x∈infinitePhysicalChart:=⟨Ioo_subset_Icc_self X,mem_univ _⟩
    have J:=I x X0
    rw [dist_comm,dist_eq_norm] at J
    exact J.le
  have L:=Lp.norm_le_of_ae_bound D.le AEA
  change ‖diskPhysicalHeightL2 (G i)-H.toLp h‖≤C*δ at L
  rw [dist_eq_norm]
  exact L.trans_lt T

theorem actual_periodic_uniform_height_identification {ι : Type*} {l : Filter ι} [NeBot l]
    {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀)
    {g : ι→ℝ→ℝ→ℝ} (G : ∀i,PhysicalFiniteGraph (g i)) (Q : ∀i,CirclePeriodicGraph (g i))
    {u : DiskEnergyHilbert} (V : u∈periodicPhysicalClosure H P)
    (L : Tendsto (fun i=>diskEnergyVector (G i)) l (𝓝 u))
    {h : ℝ×ℝ→ℝ} (Z : MemLp h 2 diskMeasure)
    (U : TendstoUniformlyOn (fun i=>measuredGraphHeight (g i)) h l infinitePhysicalChart):
    h=ᵐ[diskMeasure] (physicalClosureHeight H (periodic_gradient_closure_le H P V):DiskGradientL2) := by
  have A:=actual_periodic_physical_height_net_limit H P G Q V L
  have B:=actual_physical_uniform_height_L2_limit G Z U
  have E:=tendsto_nhds_unique B A
  rw [←E]
  exact Z.coeFn_toLp.symm

#print axioms actual_periodic_uniform_height_identification
end AdS4CFT3.DiskQES.Angular
