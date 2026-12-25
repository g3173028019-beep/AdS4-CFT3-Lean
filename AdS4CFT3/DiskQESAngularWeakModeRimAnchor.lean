import AdS4CFT3.DiskQESAngularMeasuredModeGraphRimBound
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# True cubic-power Hardy moment bound and zero UV trace in weak closure
The genuine finite graph UV moment estimate is preserved
under gradient convergence and induced L² height/moment
convergence. An actual almost-everywhere convergent
subsequence is supplied by Mathlib convergence in measure;
the gradient norms converge simultaneously. Thus the
completed weak height's measured moment retains the same
sharp t³ squared bound. Every continuous interior measured
representative then has that bound pointwise and a true
zero UV trace, including the exceptional q=0 state mode.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_measured_mode_continuous (q : ℕ) (β : ℝ):
    Continuous (actualMeasuredModeL2 q β) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have L:Tendsto (fun w:DiskGradientL2=>sqrt (2*π)*‖w-z‖) (𝓝 z) (𝓝 0):=by
    have A0:Tendsto (fun w:DiskGradientL2=>w-z) (𝓝 z) (𝓝 (z-z)):=tendsto_id.sub_const z
    have A:=A0.norm.const_mul (sqrt (2*π))
    simpa only [sub_self,norm_zero,mul_zero] using A
  exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _)
    (Eventually.of_forall fun w=>actual_measured_mode_lipschitz q β w z) L

theorem actual_measured_mode_graph_ae {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (q : ℕ) (β : ℝ):
    (actualMeasuredModeL2 q β (diskPhysicalHeightL2 H):PhysicalRadialL2)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      weakPointwiseCosMoment (measuredGraphHeight h) q β := by
  have E:=actual_cos_moment_ae_congr (physical_graph_height_memLp H).coeFn_toLp q β
  exact (actual_cos_moment_memLp (Lp.memLp (diskPhysicalHeightL2 H)) q β).coeFn_toLp.trans E

theorem actual_weak_mode_rim_ae_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) (q : ℕ) (β : ℝ):
    ∀ᵐt ∂volume.restrict (Ioo (0:ℝ) 1),t≤1/2→
      (weakPointwiseCosMoment (physicalClosureHeight H U) q β t)^2≤
        (2*π)*‖u‖^2*(4/9)*t^3 := by
  obtain ⟨g,L⟩:=physical_gradient_closure_has_actual_approximants H U
  let z:=physicalClosureHeight H U
  have Z:=physical_closure_height_actual_limit H U g L
  have M:= (actual_measured_mode_continuous q β).continuousAt.tendsto.comp Z
  obtain ⟨ns,NS,V⟩:=(tendstoInMeasure_of_tendsto_Lp M).exists_seq_tendsto_ae
  have E:∀k:ℕ,(actualMeasuredModeL2 q β (diskPhysicalHeightL2 (g k).2):PhysicalRadialL2)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      weakPointwiseCosMoment (measuredGraphHeight (g k).1) q β:=fun k=>actual_measured_mode_graph_ae (g k).2 q β
  have T0:(actualMeasuredModeL2 q β z:PhysicalRadialL2)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      weakPointwiseCosMoment z q β:=(actual_cos_moment_memLp (Lp.memLp z) q β).coeFn_toLp
  have A:∀ᵐt ∂volume.restrict (Ioo (0:ℝ) 1),∀k:ℕ,
      actualMeasuredModeL2 q β (diskPhysicalHeightL2 (g k).2) t=
        weakPointwiseCosMoment (measuredGraphHeight (g k).1) q β t:=ae_all_iff.2 E
  filter_upwards [V,A,T0,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T D X T1
  intro T2
  have L0:Tendsto (fun k:ℕ=>weakPointwiseCosMoment (measuredGraphHeight (g (ns k)).1) q β t)
      atTop (𝓝 (weakPointwiseCosMoment z q β t)):=by
    rw [X] at T
    exact T.congr (fun k=>D (ns k))
  have N0:=((L.comp NS.tendsto_atTop).norm.pow 2)
  have N1:Tendsto (fun k:ℕ=>(2*π)*‖diskEnergyVector (g (ns k)).2‖^2*(4/9)*t^3) atTop
      (𝓝 ((2*π)*‖u‖^2*(4/9)*t^3)):=
    ((N0.const_mul (2*π)).mul_const (4/9)).mul_const (t^3)
  exact le_of_tendsto_of_tendsto (L0.pow 2) N1
    (Eventually.of_forall fun k=>actual_graph_height_moment_rim_bound (g (ns k)).2 q β T1.1 T2)

theorem continuous_measured_mode_rim_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) (q : ℕ) (β : ℝ)
    {v : ℝ→ℝ} (VC : ContinuousOn v (Ioo (0:ℝ) 1))
    (V : v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (physicalClosureHeight H U) q β):
    (∀t∈Ioo (0:ℝ) (1/2),v t^2≤(2*π)*‖u‖^2*(4/9)*t^3) ∧
      Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let K:=Ioo (0:ℝ) (1/2)
  have SS:K⊆Ioo (0:ℝ) 1:=fun t T=>⟨T.1,T.2.trans (by norm_num)⟩
  have A:∀ᵐt ∂volume.restrict K,v t^2≤(2*π)*‖u‖^2*(4/9)*t^3:=by
    filter_upwards [ae_mono (Measure.restrict_mono SS le_rfl) (actual_weak_mode_rim_ae_bound H U q β),
      ae_mono (Measure.restrict_mono SS le_rfl) V,
      ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T E X
    rw [E]
    exact T X.2.le
  have E0:ContinuousOn (fun t=>v t^2) K:=(VC.mono SS).pow 2
  have E1:ContinuousOn (fun t=>(2*π)*‖u‖^2*(4/9)*t^3) K:=by fun_prop
  have B:∀t∈K,v t^2≤(2*π)*‖u‖^2*(4/9)*t^3:=by
    intro t T
    have N:∀ᵐx ∂volume.restrict K, max (v x^2) ((2*π)*‖u‖^2*(4/9)*x^3)=(2*π)*‖u‖^2*(4/9)*x^3:=by
      filter_upwards [A] with x X
      exact max_eq_right X
    have C:=Measure.eqOn_open_of_ae_eq N isOpen_Ioo (E0.sup E1) E1 T
    exact max_eq_right_iff.mp C
  refine ⟨B,?_⟩
  have L:Tendsto (fun t:ℝ=>sqrt ((2*π)*‖u‖^2*(4/9)*t^3)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have Q:Continuous (fun t:ℝ=>sqrt ((2*π)*‖u‖^2*(4/9)*t^3)):=by fun_prop
    have Z:=Q.continuousAt (x:=(0:ℝ)) |>.tendsto
    simpa using Z.mono_left (show (𝓝[>] (0:ℝ))≤𝓝 0 from nhdsWithin_le_nhds)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ L
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1/2)] with t T
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
  rw [sq_abs,sq_sqrt (by have T0:0<t:=T.1;positivity)]
  exact B t T

#print axioms continuous_measured_mode_rim_bound
end AdS4CFT3.DiskQES.Angular
