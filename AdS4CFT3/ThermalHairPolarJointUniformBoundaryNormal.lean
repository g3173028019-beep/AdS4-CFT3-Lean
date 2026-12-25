import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-! # Joint integrable terminal error for physical BF/source traces

The old holomorphic boundary theorem controls a fixed
background on a compact spectral window. To pass the
actual subtracted fields to a varying-background source
determinant, the same common integrable radial derivative
estimate now holds on a neighborhood of the combined
parameter, with no complex differentiability assumption.
This gives joint continuity of the actual terminal value
from joint finite-radius continuity and a single tail.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UniformBoundary
open Set Filter MeasureTheory Complex
open scoped Topology

def jointTerminal {X:Type*} (f:X→ℝ→ℂ) (x:X):ℂ:=limUnder atTop (f x)

theorem joint_terminal_error_of_common_normal
    {X:Type*} {f j:X→ℝ→ℂ} {cap:ℝ→ℝ} {c r:ℝ} {x:X}
    (C:∀t≥c,HasDerivAt (f x) (j x t) t)
    (B:∀t≥c,‖j x t‖≤cap t)
    (I:IntegrableOn cap (Ioi c)) (hr:c≤r):
    Tendsto (f x) atTop (𝓝 (jointTerminal f x)) ∧
    ‖jointTerminal f x-f x r‖≤∫t in Ioi r,cap t:=by
  have abs {s:ℝ}(hs:c≤s):IntegrableOn (j x) (Ioi s):=by
    apply (I.mono_set (Ioi_subset_Ioi hs)).mono'
    · have eq:(j x)=ᵐ[volume.restrict (Ioi s)] deriv (f x):=by
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi s) measurableSet_Ioi] with t h
        exact (C t (hs.trans h.le)).deriv.symm
      exact (measurable_deriv _).aestronglyMeasurable.congr eq.symm
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi s) measurableSet_Ioi] with t h
      exact B t (hs.trans h.le)
  have L:Tendsto (f x) atTop (𝓝 (jointTerminal f x)):=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun t h=>C t h.le) (abs le_rfl)
  refine ⟨L,?_⟩
  have e:=integral_Ioi_of_hasDerivAt_of_tendsto' (fun t (h:t∈Ici r)=>C t (hr.trans h)) (abs hr) L
  rw [←e]
  exact norm_integral_le_of_norm_le (I.mono_set (Ioi_subset_Ioi hr))
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono
      (fun t ht=>B t (hr.trans ht.le)))

theorem joint_terminal_continuity_of_common_normal
    {X:Type*} [TopologicalSpace X] {b:X} {f j:X→ℝ→ℂ} {cap:ℝ→ℝ} {c:ℝ}
    (I:IntegrableOn cap (Ioi c))
    (N:∀ᶠ x in 𝓝 b,(∀t≥c,HasDerivAt (f x) (j x t) t)∧(∀t≥c,‖j x t‖≤cap t))
    (finite:∀r≥c,ContinuousAt (fun x=>f x r) b):
    ContinuousAt (jointTerminal f) b:=by
  have Tail:Tendsto (fun r:ℝ=>∫t in Ioi r,cap t) atTop (𝓝 0):=tendsto_integral_Ioi_zero tendsto_id
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have e3:0<ε/3:=by linarith
  obtain ⟨r,hr⟩:=eventually_atTop.mp (Tail.eventually (Iio_mem_nhds e3))
  let s:=max c r
  have cs:c≤s:=le_max_left _ _
  have rs:r≤s:=le_max_right _ _
  have K:∫t in Ioi s,cap t<ε/3:=hr s rs
  have H0:=N.self_of_nhds
  have B:‖jointTerminal f b-f b s‖≤∫t in Ioi s,cap t:=(joint_terminal_error_of_common_normal H0.1 H0.2 I cs).2
  have J:=Metric.tendsto_nhds.mp (finite s cs).tendsto (ε/3) e3
  filter_upwards [N,J] with x H D
  have A:‖jointTerminal f x-f x s‖≤∫t in Ioi s,cap t:=(joint_terminal_error_of_common_normal H.1 H.2 I cs).2
  rw [dist_eq_norm] at D ⊢
  calc
    _=‖(jointTerminal f x-f x s)+(f x s-f b s)+(f b s-jointTerminal f b)‖:=by congr 1;ring
    _≤‖jointTerminal f x-f x s‖+‖f x s-f b s‖+‖f b s-jointTerminal f b‖:=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _<ε:=by rw [norm_sub_rev (f b s)];linarith [A,B,D,K]

#print axioms joint_terminal_continuity_of_common_normal
end AdS4CFT3.Scalar.Thermal.Polar.UniformBoundary

