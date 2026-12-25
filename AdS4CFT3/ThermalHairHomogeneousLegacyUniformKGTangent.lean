import AdS4CFT3.ThermalHairHomogeneousLegacyUniformEinsteinTangent

/-! # Actual scalar momentum and Klein–Gordon variation at first profile regularity

The auxiliary nonlinear momentum is the original physical
D r² F φ′ at every parameter. Its true ordinary parameter
derivative includes both mass and lapse perturbations. The
mixed derivative theorem for the momentum profile then gives
the true divergence-form Klein–Gordon tangent. All three
original Jacobi rows are therefore obtained from the
nonlinear equations for a uniform first-order family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

namespace LegacyUniformArealEquilibria
variable {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ p:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t V v1 v2 m χ φ p)
include A

theorem physical_momentum_parameter {r:ℝ} (hr:R<r):
    legacyUniformVariation p t r=
      qBFJacobiMomentum (qBFMetricLapse χ t) (qBFMetricBlack m t) (qBFFamilySlice φ t)
        (legacyUniformVariation m t) (legacyUniformVariation χ t) (legacyUniformVariation φ t) r:=by
  have grad:HasDerivAt (fun s=>deriv (qBFFamilySlice φ s) r)
      (deriv (legacyUniformVariation φ t) r) t:=(A.scalarJet.mixed_radial_parameter_jet hr).2
  have X:=((((A.lapse_parameter hr).mul_const (r^2)).fun_mul (A.black_parameter hr)).fun_mul grad)
  have Y:=X.congr_of_eventuallyEq (A.momentum r hr)
  have P:HasDerivAt (fun s=>p (s,r)) (legacyUniformVariation p t r) t:=A.momentumJet.parameter_jet hr
  rw [P.unique Y]
  unfold qBFJacobiMomentum qBFRadialMomentum
  field_simp [(A.radius.trans hr).ne']
  <;> ring

theorem scalar_momentum_tangent {r:ℝ} (hr:R<r):
    HasDerivAt (qBFJacobiMomentum (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (legacyUniformVariation m t) (legacyUniformVariation χ t) (legacyUniformVariation φ t))
      (qBFMetricLapse χ t r*r^2*(v2 (φ (t,r))*legacyUniformVariation φ t r-
        legacyUniformVariation χ t r*v1 (φ (t,r)))) r:=by
  have scalar:HasDerivAt (fun s=>φ (s,r)) (legacyUniformVariation φ t r) t:=A.scalarJet.parameter_jet hr
  have K:=(((A.lapse_parameter hr).mul_const (r^2)).fun_mul ((A.force r hr).comp t scalar))
  have J:=K.congr_of_eventuallyEq (A.kg r hr)
  have S:=A.momentumJet.radial_parameter_jet hr
  apply (S.congr_of_eventuallyEq (show qBFJacobiMomentum (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (legacyUniformVariation m t) (legacyUniformVariation χ t)
      (legacyUniformVariation φ t)=ᶠ[𝓝 r] legacyUniformVariation p t from by
        filter_upwards [Ioi_mem_nhds hr] with x hx using (A.physical_momentum_parameter hx).symm)).congr_deriv
  rw [J.deriv]
  simp only [Function.comp_apply]
  ring

theorem tangent:
    QBFJacobiTangent R γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (fun r=>v1 (φ (t,r))) (fun r=>v2 (φ (t,r)))
      (legacyUniformVariation m t) (legacyUniformVariation χ t) (legacyUniformVariation φ t):=
  ⟨fun r hr=>(A.scalarJet.mixed_radial_parameter_jet hr).1,
    fun r hr=>A.mass_tangent hr,fun r hr=>A.lapse_tangent hr,fun r hr=>A.scalar_momentum_tangent hr⟩

theorem actual_uniform_nonlinear_Jacobi_reduction:
    let D:=qBFMetricLapse χ t
    let F:=qBFMetricBlack m t
    let f:=qBFFamilySlice φ t
    let w:=legacyUniformVariation φ t
    let dm:=legacyUniformVariation m t
    ∃J:ℝ,(∀r>R,qBFJacobiCurrent γ D F f dm w r=J)∧
      QBFLoadedMode R D F (qBFJacobiLoad γ J D F f (fun r=>v2 (φ (t,r))) w) w∧
      ∀r>R,dm r=qBFMassRebuild γ J D F f w r:=by
  obtain ⟨J,C⟩:=qBFJacobiCurrent_constant A.background A.tangent
  refine ⟨J,C,bf_static_einstein_scalar_reduce A.background A.tangent C,?_⟩
  intro r hr
  exact qBFMassRebuild_unique (Real.exp_pos _).ne' (C r hr)

end LegacyUniformArealEquilibria

#print axioms LegacyUniformArealEquilibria.actual_uniform_nonlinear_Jacobi_reduction
end AdS4CFT3.Scalar.Thermal.Homogeneous
