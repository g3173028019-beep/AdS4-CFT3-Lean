import AdS4CFT3.ThermalHairPolarMovingHorizonReductionContinuity

/-! # Both actual regular normal inverses on a common physical slab

A single strict reference half-variation condition for
each true reduced KG and shift row persists on the joint
background/frequency neighborhood. Their actual indicial
numbers stay positive on the closed causal frequency
space, their translated normal inverse operators are
jointly continuous, and on the neighborhood the original
rows are represented by those same operators.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X} {a:ℝ}

theorem moving_reduction_half_window (R:X→ℝ) (z:X→ℂ) (N:∀x,NormalData (R x) (R x+a))
    (D:∀x,SimpleReduction (N x) (z x)) (P:MovingReductionPathContinuity R z N D x0)
    (small:‖(D x0).variation‖<(D x0).index.re/2):
    ∀ᶠ x in 𝓝 x0,‖(D x).variation‖≤(D x).index.re/2:=by
  have V:ContinuousAt (fun x=>‖(D x).variation‖) x0:=by
    have J:=P.variation.norm
    simpa only [movingSlabPullback_norm] using J
  have I:ContinuousAt (fun x=>(D x).index.re/2) x0:=(Complex.continuous_re.continuousAt.comp P.index).div_const 2
  exact ((V.sub I).eventually (Iio_mem_nhds (sub_neg.mpr small))).mono fun x hx=>le_of_lt (sub_neg.mp hx)

theorem actual_moving_KG_normal_inverse_continuity (R k:X→ℝ) (d s:X→ℝ→ℝ) (z:X→ℂ)
    (G:∀x,HorizonMetric (R x) (R x+a) (k x) (d x) (s x)) (P:MovingMetricPathContinuity R k d s G x0)
    (ap:0<a) (Z:ContinuousAt z x0) (causal:∀x,0≤(z x).re)
    (small:‖((G x0).kg (z x0)).variation‖<((G x0).kg (z x0)).index.re/2):
    let cp:=fun x=>((G x).indices_admissible (causal x)).1
    ContinuousAt (fun x=>rebaseSlabOperator (R x) a (perturbedMellin ((G x).kg (z x)) (cp x))) x0∧
    (∀ᶠ x in 𝓝 x0,Represents (scalarNormal (G x).interval (s x) (k x)) (z x) (perturbedMellin ((G x).kg (z x)) (cp x))):=by
  dsimp only
  let N:=fun x=>scalarNormal (G x).interval (s x) (k x)
  let D:=fun x=>(G x).kg (z x)
  let cp:=fun x=>((G x).indices_admissible (causal x)).1
  have C:=moving_horizon_KG_reduction_continuity R k d s z G P Z
  have half:=moving_reduction_half_window R z N D C small
  exact ⟨actual_moving_perturbedMellin_joint_continuity ap R z N D cp half C.index C.scale C.variation,
    half.mono fun x hx=>((D x).reference_inverse (cp x) hx).1⟩

theorem actual_moving_shift_normal_inverse_continuity (R k:X→ℝ) (d s:X→ℝ→ℝ) (z:X→ℂ)
    (G:∀x,HorizonMetric (R x) (R x+a) (k x) (d x) (s x)) (P:MovingMetricPathContinuity R k d s G x0)
    (ap:0<a) (Z:ContinuousAt z x0) (causal:∀x,0≤(z x).re)
    (small:‖((G x0).longitudinal (z x0)).variation‖<((G x0).longitudinal (z x0)).index.re/2):
    let cp:=fun x=>((G x).indices_admissible (causal x)).2
    ContinuousAt (fun x=>rebaseSlabOperator (R x) a (perturbedMellin ((G x).longitudinal (z x)) (cp x))) x0∧
    (∀ᶠ x in 𝓝 x0,Represents (shiftNormal (G x).interval (d x) (s x) (k x)) (z x) (perturbedMellin ((G x).longitudinal (z x)) (cp x))):=by
  dsimp only
  let N:=fun x=>shiftNormal (G x).interval (d x) (s x) (k x)
  let D:=fun x=>(G x).longitudinal (z x)
  let cp:=fun x=>((G x).indices_admissible (causal x)).2
  have C:=moving_horizon_shift_reduction_continuity R k d s z G P Z
  have half:=moving_reduction_half_window R z N D C small
  exact ⟨actual_moving_perturbedMellin_joint_continuity ap R z N D cp half C.index C.scale C.variation,
    half.mono fun x hx=>((D x).reference_inverse (cp x) hx).1⟩

#print axioms actual_moving_KG_normal_inverse_continuity
#print axioms actual_moving_shift_normal_inverse_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
