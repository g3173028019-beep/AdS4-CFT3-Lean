import AdS4CFT3.ThermalHairPolarUVTruePencil
import AdS4CFT3.ThermalHairPolarJointUniformBoundaryNormal

/-! # Actual joint BF and metric terminal continuity on the same radial tail

The old physical WindowFlow proves the sharp common
integrable normal estimates for the original UV metric
and BF traces. It is a one-background theorem, but all
constants depend only on one cutoff c, actual residual
bound M and initial amplitude L. On a varying background
apply it to the singleton containing each parameter's
actual frequency. Joint finite-radius continuity and
these same constants imply joint terminal continuity of
both BF coefficients and the metric source.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real MeasureTheory UniformBoundary
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {b:X}

def jointAngularTrace (y:X→ℝ→Cell) (x:X) (r:ℝ):ℂ:=y x r 2

def jointBFSlopeTrace (y:X→ℝ→Cell) (x:X) (r:ℝ):ℂ:=
  ((r^(3/2:ℝ):ℝ):ℂ)*y x r 4

def jointBFValueTrace (y:X→ℝ→Cell) (x:X) (r:ℝ):ℂ:=
  ((r^(3/2:ℝ):ℝ):ℂ)*y x r 3-(Real.log r:ℂ)*jointBFSlopeTrace y x r

def jointUVResidual (q:X→ℝ→Geo) (γ lam z:X→ℂ) (y:X→ℝ→Cell) (x:X) (r:ℝ):Cell:=
  residual (q x r) (γ x) (lam x) (z x) (y x r)

structure JointActualWindowFlow (c M L:ℝ) (q:X→ℝ→Geo) (γ lam z:X→ℂ) (y:X→ℝ→Cell):Prop where
  cutoff : 1<c
  error_nonneg : 0≤M
  small : M/c≤1/2
  initial : ∀ᶠ x in 𝓝 b,‖y x c‖≤L
  remainder : ∀ᶠ x in 𝓝 b,∀r≥c,∀v:Cell,‖residual (q x r) (γ x) (lam x) (z x) v‖≤(M/r)*‖v‖
  radial : ∀ᶠ x in 𝓝 b,∀r≥c,HasDerivAt (y x) ((r:ℂ)⁻¹ • (damp (y x r)+jointUVResidual q γ lam z y x r)) r

theorem JointActualWindowFlow.singleton_window {c M L:ℝ} {q:X→ℝ→Geo} {γ lam z:X→ℂ} {y:X→ℝ→Cell}
    (F:JointActualWindowFlow (b:=b) c M L q γ lam z y):
    ∀ᶠ x in 𝓝 b,WindowFlow {z x} c M L (q x) (γ x) (lam x) (fun _=>y x):=by
  filter_upwards [F.initial,F.remainder,F.radial] with x hx R E
  refine ⟨F.cutoff,F.error_nonneg,F.small,fun _ _=>hx,?_,?_⟩
  · intro w hw r hr v
    rw [Set.mem_singleton_iff.mp hw]
    exact R r hr v
  · intro w hw r hr
    rw [Set.mem_singleton_iff.mp hw]
    exact E r hr

theorem joint_actual_UV_metric_source_continuity {c M L:ℝ} {q:X→ℝ→Geo} {γ lam z:X→ℂ} {y:X→ℝ→Cell}
    (F:JointActualWindowFlow (b:=b) c M L q γ lam z y)
    (finite:∀r≥c,ContinuousAt (fun x=>y x r) b):
    ContinuousAt (jointTerminal (jointAngularTrace y)) b:=by
  let cap:=fun r:ℝ=>(2*M*L)*r^(-(2:ℝ))
  have J:∀ᶠ x in 𝓝 b,(∀r≥c,HasDerivAt (jointAngularTrace y x) (jointUVResidual q γ lam z y x r 2/(r:ℂ)) r)∧
      (∀r≥c,‖jointUVResidual q γ lam z y x r 2/(r:ℂ)‖≤cap r):=by
    filter_upwards [F.singleton_window] with x W
    have C:=W.common_metric
    exact ⟨fun r hr=>C.derivative (z x) (Set.mem_singleton _) r hr,fun r hr=>C.bound (z x) (Set.mem_singleton _) r hr⟩
  have I:IntegrableOn cap (Ioi c):=(F.singleton_window.self_of_nhds.common_metric).integrable
  exact joint_terminal_continuity_of_common_normal I J (fun r hr=>(continuous_apply 2).continuousAt.comp (finite r hr))

theorem joint_actual_UV_slope_source_continuity {c M L:ℝ} {q:X→ℝ→Geo} {γ lam z:X→ℂ} {y:X→ℝ→Cell}
    (F:JointActualWindowFlow (b:=b) c M L q γ lam z y)
    (finite:∀r≥c,ContinuousAt (fun x=>y x r) b):
    ContinuousAt (jointTerminal (jointBFSlopeTrace y)) b:=by
  let cap:=fun r:ℝ=>monitor c M L*r^(-(5/4:ℝ))
  let D:=fun x r=>((r^(1/2:ℝ):ℝ):ℂ)*jointUVResidual q γ lam z y x r 4
  have J:∀ᶠ x in 𝓝 b,(∀r≥c,HasDerivAt (jointBFSlopeTrace y x) (D x r) r)∧(∀r≥c,‖D x r‖≤cap r):=by
    filter_upwards [F.singleton_window] with x W
    have C:=W.common_momentum
    exact ⟨fun r hr=>C.derivative (z x) (Set.mem_singleton _) r hr,fun r hr=>C.bound (z x) (Set.mem_singleton _) r hr⟩
  have I:IntegrableOn cap (Ioi c):=(F.singleton_window.self_of_nhds.common_momentum).integrable
  exact joint_terminal_continuity_of_common_normal I J (fun r hr=>continuousAt_const.mul ((continuous_apply 4).continuousAt.comp (finite r hr)))

theorem joint_actual_UV_value_source_continuity {c M L:ℝ} {q:X→ℝ→Geo} {γ lam z:X→ℂ} {y:X→ℝ→Cell}
    (F:JointActualWindowFlow (b:=b) c M L q γ lam z y)
    (finite:∀r≥c,ContinuousAt (fun x=>y x r) b):
    ContinuousAt (jointTerminal (jointBFValueTrace y)) b:=by
  let cap:=fun r:ℝ=>(9*monitor c M L)*r^(-(9/8):ℝ)
  let D:=fun x r=>((r^(1/2:ℝ):ℝ):ℂ)*(jointUVResidual q γ lam z y x r 3-(Real.log r:ℂ)*jointUVResidual q γ lam z y x r 4)
  have J:∀ᶠ x in 𝓝 b,(∀r≥c,HasDerivAt (jointBFValueTrace y x) (D x r) r)∧(∀r≥c,‖D x r‖≤cap r):=by
    filter_upwards [F.singleton_window] with x W
    have C:=W.common_value
    exact ⟨fun r hr=>C.derivative (z x) (Set.mem_singleton _) r hr,fun r hr=>C.bound (z x) (Set.mem_singleton _) r hr⟩
  have I:IntegrableOn cap (Ioi c):=(F.singleton_window.self_of_nhds.common_value).integrable
  apply joint_terminal_continuity_of_common_normal I J
  intro r hr
  exact (continuousAt_const.mul ((continuous_apply 3).continuousAt.comp (finite r hr))).sub
    (continuousAt_const.mul (continuousAt_const.mul ((continuous_apply 4).continuousAt.comp (finite r hr))))

theorem joint_actual_UV_Robin_source_continuity {c M L:ℝ} {q:X→ℝ→Geo} {γ lam z:X→ℂ} {y:X→ℝ→Cell}
    (F:JointActualWindowFlow (b:=b) c M L q γ lam z y)
    (finite:∀r≥c,ContinuousAt (fun x=>y x r) b) (κ:X→ℂ) (K:ContinuousAt κ b):
    ContinuousAt (fun x=>κ x*jointTerminal (jointBFSlopeTrace y) x-jointTerminal (jointBFValueTrace y) x) b:=
  (K.mul (joint_actual_UV_slope_source_continuity F finite)).sub (joint_actual_UV_value_source_continuity F finite)

#print axioms joint_actual_UV_metric_source_continuity
#print axioms joint_actual_UV_Robin_source_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
