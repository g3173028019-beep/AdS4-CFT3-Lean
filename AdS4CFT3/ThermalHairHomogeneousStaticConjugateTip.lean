import AdS4CFT3.ThermalHairHomogeneousStaticForcedConjugationCore

/-! # Boundary derivative trace under complex conjugation

On the real radial exterior complex conjugation is real-linear
and continuous. The actual radial derivative has the conjugate
trace at the physical horizon; no independent reality assumption
enters the static solution comparison.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set Complex ComplexConjugate
open scoped Topology

theorem static_conjugate_derivative_tip {R:ℝ} {v:ℝ→ℂ} {uH:ℂ}
    (D:∀r>R,DifferentiableAt ℝ v r)
    (H:Tendsto (deriv v) (𝓝[>]R) (𝓝 uH)):
    Tendsto (deriv (fun r=>conj (v r))) (𝓝[>]R) (𝓝 (conj uH)):=by
  apply (Complex.continuous_conj.continuousAt.tendsto.comp H).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (static_scalar_conjugate_jet (D r hr)).deriv.symm

#print axioms static_conjugate_derivative_tip
end AdS4CFT3.Scalar.Thermal.Homogeneous
