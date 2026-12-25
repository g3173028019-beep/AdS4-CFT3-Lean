import AdS4CFT3.ThermalHairHomogeneousPhysicalHorizonCurveChart

/-! # Genuine nonlinear state-coordinate inverse and static energy Hessian

Unlike the source inverse, the state-coordinate inverse (S,α) has
determinant −(kR/2) σ α_a. This local chart exists at nonzero scalar
response and nonextremal finite entropy normalization even if the
thermal-source determinant vanishes. The derivative of its physical
energy work vector (T,N j) is exactly the equilibrium state Hessian.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

namespace RealStaticStateResponse
variable (M:RealStaticStateResponse)

def stateGradientHessian:(ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  realThermalJacobian M.hSS M.hSα M.hαS M.hαα

def physicalEnergyGradientScaling (N:ℝ):(ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  realThermalJacobian 1 0 0 N

theorem horizon_state_inverse_det (p u:ℝ) (un:u≠0) (sn:M.σ≠0) (an:M.αa≠0):
    0*(-p*M.αa+u*M.αJ)-(u*M.σ)*M.αa≠0:=by
  simp only [zero_mul,zero_sub,neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero un sn) an

def horizonStateEquiv (p u:ℝ) (un:u≠0) (sn:M.σ≠0) (an:M.αa≠0):
    (ℝ×ℝ)≃L[ℝ](ℝ×ℝ):=
  realThermalJacobianEquiv 0 (u*M.σ) M.αa (-p*M.αa+u*M.αJ)
    (M.horizon_state_inverse_det p u un sn an)

theorem horizon_state_equiv_eq (p u:ℝ) (un:u≠0) (sn:M.σ≠0) (an:M.αa≠0):
    (M.horizonStateEquiv p u un sn an:(ℝ×ℝ)→L[ℝ](ℝ×ℝ))=M.horizonStateJacobian p u:=
  realThermalJacobianEquiv_eq _ _ _ _ _

theorem horizon_state_inverse_controls (p u:ℝ) (un:u≠0) (sn:M.σ≠0) (an:M.αa≠0)
    (y:ℝ×ℝ):
    horizonControlJacobian p u ((M.horizonStateEquiv p u un sn an).symm y)=
      (M.astate y.1 y.2,M.Jstate y.1):=by
  let x:=(M.horizonStateEquiv p u un sn an).symm y
  have E:M.horizonStateEquiv p u un sn an x=y:=(M.horizonStateEquiv p u un sn an).apply_symm_apply y
  change (M.horizonStateEquiv p u un sn an:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) x=y at E
  rw [M.horizon_state_equiv_eq,M.horizon_state_jacobian_apply] at E
  have eS:=congrArg Prod.fst E
  have eA:=congrArg Prod.snd E
  change M.σ*(u*x.2)=y.1 at eS
  change M.αa*(x.1-p*x.2)+M.αJ*(u*x.2)=y.2 at eA
  have j:u*x.2=M.Jstate y.1:=by
    unfold Jstate
    apply (eq_div_iff sn).mpr
    linarith only [show M.σ*(u*x.2)=u*x.2*M.σ by ring,eS]
  have a:x.1-p*x.2=M.astate y.1 y.2:=by
    unfold astate
    apply (eq_div_iff an).mpr
    rw [j] at eA
    linarith only [eA,show M.αa*(x.1-p*x.2)=(x.1-p*x.2)*M.αa by ring]
  change horizonControlJacobian p u x=_
  apply Prod.ext
  · simp [horizonControlJacobian,realThermalJacobian,smul_eq_mul]
    linarith
  · simp [horizonControlJacobian,realThermalJacobian,smul_eq_mul,j]

theorem horizon_state_inverse_gradient_derivative
    (p u:ℝ) (un:u≠0) (sn:M.σ≠0) (an:M.αa≠0):
    (physicalEnergyGradientScaling M.N).comp
      ((M.horizonSourceJacobian p u).comp
        ((M.horizonStateEquiv p u un sn an).symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)))=
      M.stateGradientHessian:=by
  apply ContinuousLinearMap.ext
  intro v
  change physicalEnergyGradientScaling M.N
    (M.horizonSourceJacobian p u ((M.horizonStateEquiv p u un sn an).symm v))=M.stateGradientHessian v
  rw [M.horizon_source_jacobian_factor]
  change physicalEnergyGradientScaling M.N
    (M.sourceJacobian (horizonControlJacobian p u ((M.horizonStateEquiv p u un sn an).symm v)))=_
  rw [M.horizon_state_inverse_controls p u un sn an]
  have t:=M.state_temperature_response sn an v.1 v.2
  have j:=M.state_source_response sn an v.1 v.2
  apply Prod.ext
  · simpa [physicalEnergyGradientScaling,sourceJacobian,stateGradientHessian,realThermalJacobian,temp,smul_eq_mul] using t
  · simpa [physicalEnergyGradientScaling,sourceJacobian,stateGradientHessian,realThermalJacobian,source,smul_eq_mul] using j

theorem actual_horizon_state_local_inverse
    {F S:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ} {p u:ℝ} (un:u≠0) (sn:M.σ≠0) (an:M.αa≠0)
    (C:ContDiffAt ℝ 1 S x) (D:HasFDerivAt S (M.horizonStateJacobian p u) x)
    (FD:HasFDerivAt F (M.horizonSourceJacobian p u) x):
    ∃g:(ℝ×ℝ)→(ℝ×ℝ),g (S x)=x∧
      (∀ᶠ z in 𝓝 x,g (S z)=z)∧(∀ᶠ y in 𝓝 (S x),S (g y)=y)∧
      HasFDerivAt g ((M.horizonStateEquiv p u un sn an).symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (S x)∧
      HasFDerivAt ((physicalEnergyGradientScaling M.N) ∘ F ∘ g) M.stateGradientHessian (S x):=by
  obtain ⟨g,gx,l,r,gi⟩:=actual_nonlinear_thermal_source_local_inverse (M.horizon_state_inverse_det p u un sn an) C D
  have FF:HasFDerivAt F (M.horizonSourceJacobian p u) (g (S x)):=by rwa [gx]
  refine ⟨g,gx,l,r,gi,?_⟩
  change HasFDerivAt g ((M.horizonStateEquiv p u un sn an).symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (S x) at gi
  simpa only [M.horizon_state_inverse_gradient_derivative p u un sn an] using
    (physicalEnergyGradientScaling M.N).hasFDerivAt.comp (S x) (FF.comp (S x) gi)

end RealStaticStateResponse

#print axioms RealStaticStateResponse.actual_horizon_state_local_inverse
end AdS4CFT3.Scalar.Thermal.Homogeneous
