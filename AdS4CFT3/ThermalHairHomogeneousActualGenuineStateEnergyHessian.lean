import AdS4CFT3.ThermalHairHomogeneousGenuineHorizonChartObservation
import AdS4CFT3.ThermalHairHomogeneousActualNegativeStateDirection

/-! # Actual state energy Hessian and descending nonlinear thermodynamic directions

A genuine physical horizon family with nearby independent actual
branches gives the first law in ordinary state coordinates (S,α)
through the actual C¹ inverse. The physical Hessian is the exact
canonical static response. Every strictly negative quadratic
direction of that Hessian is a genuine nearby descent direction
for the physical energy at fixed intensive source data. In
particular negative fixed-entropy scalar curvature gives descent
along δS=0, δα>0. No independently postulated gradient law or
quadratic approximation substitutes for the actual potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

namespace GenuineHorizonChartObservation
variable {N:ℝ} {F S:(ℝ×ℝ)→(ℝ×ℝ)} {G:(ℝ×ℝ)→ℝ} {x:ℝ×ℝ}
    (O:GenuineHorizonChartObservation N F S G x)

theorem actual_state_chart_energy_hessian_from_physical_curves
    (un:O.u≠0) (sn:O.response.σ≠0) (an:O.response.αa≠0)
    (D:ContDiffAt ℝ 1 F x) (SD:ContDiffAt ℝ 1 S x) (GD:ContDiffAt ℝ 1 G x)
    (obs:∀ᶠ z in 𝓝 x,Nonempty (GenuineHorizonChartObservation N F S G z)):
    let E:=physicalHorizonEnergyChart N G F S
    ∃g:(ℝ×ℝ)→(ℝ×ℝ),g (S x)=x∧ContDiffAt ℝ 1 g (S x)∧
      (∀ᶠ z in 𝓝 x,g (S z)=z)∧(∀ᶠ y in 𝓝 (S x),S (g y)=y)∧
      HasFDerivAt ((RealStaticStateResponse.physicalEnergyGradientScaling N) ∘ F ∘ g)
        O.response.stateGradientHessian (S x)∧
      (∀ᶠ y in 𝓝 (S x),HasFDerivAt (E ∘ g) (physicalEnergyWork (F (g y)) N) y):=by
  have ⟨FJ,SJ⟩:=O.actual_horizon_chart_jets (D.differentiableAt (by norm_num)) (SD.differentiableAt (by norm_num))
  let L:=O.response.horizonStateEquiv O.p O.u un sn an
  have S0:HasFDerivAt S (L:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) x:=by
    rw [O.response.horizon_state_equiv_eq];exact SJ
  have strict:=SD.hasStrictFDerivAt S0 (by norm_num)
  let g:=SD.localInverse S0 (by norm_num)
  have gx:g (S x)=x:=SD.localInverse_apply_image S0 (by norm_num)
  have GC:ContDiffAt ℝ 1 g (S x):=SD.to_localInverse S0 (by norm_num)
  have l:∀ᶠ z in 𝓝 x,g (S z)=z:=strict.eventually_left_inverse
  have r:∀ᶠ y in 𝓝 (S x),S (g y)=y:=strict.eventually_right_inverse
  have gi:HasFDerivAt g (L.symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (S x):=strict.to_localInverse.hasFDerivAt
  have FF:HasFDerivAt F (O.response.horizonSourceJacobian O.p O.u) (g (S x)):=by rwa [gx]
  have GG:HasFDerivAt ((RealStaticStateResponse.physicalEnergyGradientScaling O.response.N) ∘ F ∘ g)
        O.response.stateGradientHessian (S x):=by
    simpa only [L,O.response.horizon_state_inverse_gradient_derivative O.p O.u un sn an] using
      (RealStaticStateResponse.physicalEnergyGradientScaling O.response.N).hasFDerivAt.comp (S x) (FF.comp (S x) gi)
  rw [O.normalization] at GG
  have H:= (genuine_physical_nearby_horizon_first_laws D SD GD obs).mono fun _ e=>e.2
  have Law:=actual_local_state_first_law_transport gx GC SD r H
  refine ⟨g,gx,GC,l,r,GG,?_⟩
  filter_upwards [Law] with y e
  simpa only [state_gradient_covector_eq] using e

theorem actual_genuine_state_hessian_negative_directions_descend
    (un:O.u≠0) (sn:O.response.σ≠0) (an:O.response.αa≠0)
    (D:ContDiffAt ℝ 1 F x) (SD:ContDiffAt ℝ 1 S x) (GD:ContDiffAt ℝ 1 G x)
    (obs:∀ᶠ z in 𝓝 x,Nonempty (GenuineHorizonChartObservation N F S G z)):
    let E:=physicalHorizonEnergyChart N G F S
    ∃g:(ℝ×ℝ)→(ℝ×ℝ),g (S x)=x∧ContDiffAt ℝ 1 g (S x)∧
      (∀ᶠ z in 𝓝 x,g (S z)=z)∧(∀ᶠ y in 𝓝 (S x),S (g y)=y)∧
      ∀v:ℝ×ℝ,O.response.quadratic v.1 v.2<0→
        ∀ᶠ s in 𝓝[>](0:ℝ),E (g (S x+s • v))-s*physicalEnergyWork (F x) N v<E x:=by
  obtain ⟨g,gx,GC,l,r,GG,Law⟩:=O.actual_state_chart_energy_hessian_from_physical_curves un sn an D SD GD obs
  have law:∀ᶠ y in 𝓝 (S x),HasFDerivAt (physicalHorizonEnergyChart N G F S ∘ g)
      (statePairCovector (RealStaticStateResponse.physicalEnergyGradientScaling N (F (g y)))) y:=by
    filter_upwards [Law] with y e
    simpa only [state_gradient_covector_eq] using e
  refine ⟨g,gx,GC,l,r,?_⟩
  intro v neg
  have neg':statePairing (O.response.stateGradientHessian v) v<0:=by
    rw [O.response.state_hessian_pairing_quadratic]
    exact neg
  have L:=actual_negative_hessian_direction_energy_descent GG neg' law
  filter_upwards [L] with s e
  change physicalHorizonEnergyChart N G F S (g (S x+s • v))-
    s*statePairing (RealStaticStateResponse.physicalEnergyGradientScaling N (F (g (S x)))) v<
      physicalHorizonEnergyChart N G F S (g (S x)) at e
  rw [gx,←state_pair_covector_apply,state_gradient_covector_eq] at e
  exact e

theorem actual_negative_fixed_entropy_curvature_descends
    (un:O.u≠0) (sn:O.response.σ≠0) (an:O.response.αa≠0)
    (D:ContDiffAt ℝ 1 F x) (SD:ContDiffAt ℝ 1 S x) (GD:ContDiffAt ℝ 1 G x)
    (obs:∀ᶠ z in 𝓝 x,Nonempty (GenuineHorizonChartObservation N F S G z))
    (neg:O.response.hαα<0):
    let E:=physicalHorizonEnergyChart N G F S
    ∃g:(ℝ×ℝ)→(ℝ×ℝ),g (S x)=x∧
      (∀ᶠ s in 𝓝[>](0:ℝ),
        E (g ((S x).1,(S x).2+s))-(N*(F x).2)*s<E x):=by
  obtain ⟨g,gx,_,_,_,H⟩:=O.actual_genuine_state_hessian_negative_directions_descend un sn an D SD GD obs
  have Q:O.response.quadratic 0 1<0:=by simpa [RealStaticStateResponse.quadratic] using neg
  refine ⟨g,gx,?_⟩
  filter_upwards [H (0,1) Q] with s e
  have eq:(S x)+(0,s)=((S x).1,(S x).2+s):=by apply Prod.ext <;> simp
  simpa [physicalEnergyWork,smul_eq_mul,mul_comm s,eq] using e

end GenuineHorizonChartObservation

#print axioms GenuineHorizonChartObservation.actual_genuine_state_hessian_negative_directions_descend
#print axioms GenuineHorizonChartObservation.actual_negative_fixed_entropy_curvature_descends
end AdS4CFT3.Scalar.Thermal.Homogeneous
