import AdS4CFT3.ThermalHairHomogeneousLegacyUniformArealEquilibria

/-! # Vary the genuine nonlinear original Einstein equations with local Banach first jets

The ordinary lapse and mass perturbations obey the full
original linearized areal equations. The local mixed
derivative theorem converts the derivative of each nonlinear
radial equation into the radial derivative of its actual
ordinary parameter tangent. The scalar backreaction is
included; no joint C² family or independent linearized
Einstein equation is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

namespace LegacyUniformArealEquilibria
variable {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ p:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t V v1 v2 m χ φ p)
include A

theorem mass_tangent {r:ℝ} (hr:R<r):
    HasDerivAt (legacyUniformVariation m t)
      (qBFJacobiMassLoad γ (qBFMetricBlack m t) (qBFFamilySlice φ t)
        (fun x=>v1 (φ (t,x))) (legacyUniformVariation m t) (legacyUniformVariation φ t) r) r:=by
  have grad:HasDerivAt (fun s=>deriv (qBFFamilySlice φ s) r)
      (deriv (legacyUniformVariation φ t) r) t:=(A.scalarJet.mixed_radial_parameter_jet hr).2
  have scalar:HasDerivAt (fun s=>φ (s,r)) (legacyUniformVariation φ t r) t:=A.scalarJet.parameter_jet hr
  have F:=((A.black_parameter hr).fun_mul (grad.fun_pow 2)).div_const 2
  have H:=((F.fun_add ((A.potential r hr).comp t scalar)).const_mul (γ*r^2))
  have J:=H.congr_of_eventuallyEq (A.mass r hr)
  apply (A.massJet.radial_parameter_jet hr).congr_deriv
  rw [J.deriv]
  unfold qBFJacobiMassLoad
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Function.comp_apply]
  field_simp [(A.radius.trans hr).ne']
  <;> ring

theorem lapse_tangent {r:ℝ} (hr:R<r):
    HasDerivAt (legacyUniformVariation χ t)
      (qBFJacobiLapseLoad γ (qBFFamilySlice φ t) (legacyUniformVariation φ t) r) r:=by
  have grad:HasDerivAt (fun s=>deriv (qBFFamilySlice φ s) r)
      (deriv (legacyUniformVariation φ t) r) t:=(A.scalarJet.mixed_radial_parameter_jet hr).2
  have H:=((grad.fun_pow 2).const_mul (-(γ*r))).congr_of_eventuallyEq (A.lapse r hr)
  apply (A.lapseJet.radial_parameter_jet hr).congr_deriv
  rw [H.deriv]
  unfold qBFJacobiLapseLoad
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

end LegacyUniformArealEquilibria

#print axioms LegacyUniformArealEquilibria.mass_tangent
#print axioms LegacyUniformArealEquilibria.lapse_tangent
end AdS4CFT3.Scalar.Thermal.Homogeneous
